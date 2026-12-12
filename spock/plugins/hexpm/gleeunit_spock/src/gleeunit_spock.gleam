import gleam/float
import gleam/int
import gleam/list
import gleam/option.{type Option, None, Some}
import gleam/string

/// JSON-compatible value encoded into a `spock trace` NDJSON observation.
pub type JsonValue {
  JsonNull
  JsonBool(Bool)
  JsonInt(Int)
  JsonFloat(Float)
  JsonString(String)
  JsonArray(List(JsonValue))
  JsonObject(List(#(String, JsonValue)))
}

/// Shorthand JSON constructors for readable state snapshots.
pub fn null() -> JsonValue {
  JsonNull
}

pub fn bool(value: Bool) -> JsonValue {
  JsonBool(value)
}

pub fn int(value: Int) -> JsonValue {
  JsonInt(value)
}

pub fn float(value: Float) -> JsonValue {
  JsonFloat(value)
}

pub fn string(value: String) -> JsonValue {
  JsonString(value)
}

pub fn array(values: List(JsonValue)) -> JsonValue {
  JsonArray(values)
}

pub fn object(fields: List(#(String, JsonValue))) -> JsonValue {
  JsonObject(fields)
}

/// Immutable builder for an explicit execution trace.
pub opaque type Trace {
  Trace(lines: List(String))
}

/// Options controlling `spock trace` invocation and coverage gates.
///
/// `expect/3` and `assert_conforms/3` default to strict coverage:
/// `require_all_actions: True`, `require_all_fields: True`, `max_stutters: Some(0)`.
/// Use `partial(defaults())` to opt out for partial scenario tests.
pub type Options {
  Options(
    model: Option(String),
    root: Option(String),
    spock_bin: Option(String),
    max_states: Option(Int),
    timeout_ms: Int,
    partial: Bool,
    require_all_actions: Bool,
    require_actions: List(String),
    require_all_fields: Bool,
    require_fields: List(String),
    max_stutters: Option(Int),
  )
}

/// Validated semantic outcome of a `spock trace --json` report.
pub type Outcome {
  Matches
  Diverges(line: Int)
  Invariant(name: String, line: Int)
  StepProperty(name: String, line: Int)
  Coverage(errors: List(String))
  CheckerError(message: String)
}

/// Validated v1 JSON report from `spock trace --json`.
pub type Report {
  Report(
    spec: String,
    model: Option(String),
    outcome: Outcome,
    states: Int,
    matched: Int,
    exit_code: Int,
    summary_text: String,
  )
}

/// Missing binary, timeout, or invalid CLI JSON/exit-code protocol.
pub type ProtocolError {
  ProtocolError(message: String)
}

/// Strict defaults: all actions required, all fields required, 0 stutters allowed.
pub fn defaults() -> Options {
  Options(
    model: None,
    root: None,
    spock_bin: None,
    max_states: None,
    timeout_ms: 30_000,
    partial: False,
    require_all_actions: True,
    require_actions: [],
    require_all_fields: True,
    require_fields: [],
    max_stutters: Some(0),
  )
}

/// Relax strict coverage defaults for partial scenario tests.
pub fn partial(options: Options) -> Options {
  Options(
    ..options,
    partial: True,
    require_all_actions: False,
    require_all_fields: False,
    max_stutters: None,
  )
}

/// Set the target model name on `options`.
pub fn with_model(options: Options, model: String) -> Options {
  Options(..options, model: Some(model))
}

/// Override the `spock` executable path on `options`.
pub fn with_spock_bin(options: Options, path: String) -> Options {
  Options(..options, spock_bin: Some(path))
}

// -------------------------------------------------------------------
// One-line `use` expectations & zero-cost emitters
// -------------------------------------------------------------------

/// Collect emitted trace events while `body` runs, then assert conformance
/// against `spec` and `model` with strict coverage defaults.
///
/// ```gleam
/// pub fn conforms_test() {
///   use <- spock.expect("spec/stock_ledger.spock", model: "conserved")
///
///   ledger.new(2)
///   |> ledger.reserve()
///   |> ledger.cancel()
/// }
/// ```
pub fn expect(spec: String, model model: String, run body: fn() -> a) -> a {
  expect_with(spec, defaults() |> with_model(model), body)
}

/// Same as `expect/3` with custom `Options` (e.g. `defaults() |> partial()`).
pub fn expect_with(
  spec: String,
  options: Options,
  run body: fn() -> a,
) -> a {
  let handle = start_collector_ffi()
  let result = body()
  let ndjson = finish_collector_ffi(handle)
  let _ = assert_conforms_ndjson(ndjson, spec, options)
  result
}

/// Emit the initial observed state (forwards to `:spock` / `:telemetry` on BEAM;
/// scoped collector or no-op in prod on JS).
pub fn emit_init(fields: List(#(String, JsonValue))) -> Nil {
  emit_init_ffi(encode_value(JsonObject(fields)))
}

/// Emit a named action step and observed post-state.
pub fn emit_step(action: String, fields: List(#(String, JsonValue))) -> Nil {
  emit_step_ffi(action, encode_value(JsonArray([])), encode_value(JsonObject(fields)))
}

/// Emit a named action step with positional args and observed post-state.
pub fn emit_step_with_args(
  action: String,
  args: List(JsonValue),
  fields: List(#(String, JsonValue)),
) -> Nil {
  emit_step_ffi(action, encode_value(JsonArray(args)), encode_value(JsonObject(fields)))
}

/// Emit an unlabeled state observation.
pub fn emit_observe(fields: List(#(String, JsonValue))) -> Nil {
  emit_observe_ffi(encode_value(JsonObject(fields)))
}

// -------------------------------------------------------------------
// Explicit Trace Builder & Verification API
// -------------------------------------------------------------------

/// Create an empty trace recorder.
pub fn new() -> Trace {
  Trace(lines: [])
}

/// Record the initial observed state. Must be the first record in the trace.
pub fn init(trace: Trace, fields: List(#(String, JsonValue))) -> Trace {
  case trace.lines {
    [] -> {
      let line = encode_value(JsonObject([#("state", JsonObject(fields))]))
      Trace(lines: [line])
    }
    _ -> panic as "gleeunit_spock.init must be called before any step or observe"
  }
}

/// Record a named action step and observed post-state (with empty args `[]`).
pub fn step(
  trace: Trace,
  action: String,
  fields: List(#(String, JsonValue)),
) -> Trace {
  step_with_args(trace, action, [], fields)
}

/// Record a named action step with positional args and observed post-state.
pub fn step_with_args(
  trace: Trace,
  action: String,
  args: List(JsonValue),
  fields: List(#(String, JsonValue)),
) -> Trace {
  case action {
    "" -> panic as "gleeunit_spock: action name must not be empty"
    _ -> {
      let line =
        encode_value(
          JsonObject([
            #("action", JsonString(action)),
            #("args", JsonArray(args)),
            #("state", JsonObject(fields)),
          ]),
        )
      Trace(lines: [line, ..trace.lines])
    }
  }
}

/// Record an unlabeled state observation.
pub fn observe(trace: Trace, fields: List(#(String, JsonValue))) -> Trace {
  let line = encode_value(JsonObject([#("state", JsonObject(fields))]))
  Trace(lines: [line, ..trace.lines])
}

/// Serialize the trace to newline-delimited JSON.
pub fn to_ndjson(trace: Trace) -> String {
  case trace.lines {
    [] -> ""
    lines ->
      lines
      |> list.reverse
      |> string.join("\n")
      |> string.append("\n")
  }
}

/// Check `trace` against `spec` using `spock trace --json`.
pub fn check(
  trace: Trace,
  spec: String,
  options: Options,
) -> Result(Report, ProtocolError) {
  check_ndjson(to_ndjson(trace), spec, options)
}

/// Check raw NDJSON against `spec`.
pub fn check_ndjson(
  ndjson: String,
  spec: String,
  options: Options,
) -> Result(Report, ProtocolError) {
  case string.trim(ndjson) {
    "" -> Error(ProtocolError("cannot check an empty trace"))
    _ -> {
      let args = build_args(spec, options)
      let bin = option.unwrap(options.spock_bin, "")
      let expected_model = option.unwrap(options.model, "")
      run_ffi(bin, args, ndjson, options.timeout_ms, expected_model)
    }
  }
}

/// Returns True when the report is a complete matching trace.
pub fn matches(report: Report) -> Bool {
  case report.outcome, report.exit_code {
    Matches, 0 -> True
    _, _ -> False
  }
}

/// Format a rich diagnostic summary for a report (including diffs and matched trace).
pub fn summary(report: Report) -> String {
  report.summary_text
}

/// Assert that `trace` conforms to `spec`, panicking with a diagnostic summary on failure.
pub fn assert_conforms(trace: Trace, spec: String, options: Options) -> Report {
  assert_conforms_ndjson(to_ndjson(trace), spec, options)
}

fn assert_conforms_ndjson(
  ndjson: String,
  spec: String,
  options: Options,
) -> Report {
  case check_ndjson(ndjson, spec, options) {
    Ok(report) ->
      case matches(report) {
        True -> report
        False -> {
          let msg = summary(report)
          panic as msg
        }
      }
    Error(ProtocolError(msg)) -> panic as msg
  }
}

fn build_args(spec: String, options: Options) -> List(String) {
  let base = ["trace", spec, "-"]
  let a1 = case options.model {
    Some(m) -> list.append(base, ["--model", m])
    None -> base
  }
  let a2 = case options.root {
    Some(r) -> list.append(a1, ["--root", r])
    None -> a1
  }
  let a3 = case options.max_states {
    Some(n) -> list.append(a2, ["--max-states", int.to_string(n)])
    None -> a2
  }
  let a4 = case options.require_all_actions && !options.partial {
    True -> list.append(a3, ["--require-all-actions"])
    False -> a3
  }
  let a5 = case options.require_actions {
    [] -> a4
    actions ->
      list.append(a4, ["--require-actions", string.join(actions, ",")])
  }
  let a6 = case options.require_all_fields && !options.partial {
    True -> list.append(a5, ["--require-all-fields"])
    False -> a5
  }
  let a7 = case options.require_fields {
    [] -> a6
    fields -> list.append(a6, ["--require-fields", string.join(fields, ",")])
  }
  let a8 = case options.partial, options.max_stutters {
    True, _ -> a7
    False, Some(n) -> list.append(a7, ["--max-stutters", int.to_string(n)])
    False, None -> a7
  }
  list.append(a8, ["--json"])
}

fn encode_value(value: JsonValue) -> String {
  case value {
    JsonNull -> "null"
    JsonBool(True) -> "true"
    JsonBool(False) -> "false"
    JsonInt(n) -> int.to_string(n)
    JsonFloat(f) -> float.to_string(f)
    JsonString(s) -> "\"" <> escape_string(s) <> "\""
    JsonArray(items) ->
      "[" <> string.join(list.map(items, encode_value), ",") <> "]"
    JsonObject(entries) ->
      "{"
      <> string.join(
        list.map(entries, fn(entry) {
          let #(k, v) = entry
          "\"" <> escape_string(k) <> "\":" <> encode_value(v)
        }),
        ",",
      )
      <> "}"
  }
}

fn escape_string(s: String) -> String {
  s
  |> string.replace("\\", "\\\\")
  |> string.replace("\"", "\\\"")
  |> string.replace("\n", "\\n")
  |> string.replace("\r", "\\r")
  |> string.replace("\t", "\\t")
}

type CollectorHandle

@external(erlang, "gleeunit_spock_ffi", "start_collector")
@external(javascript, "./gleeunit_spock_ffi.mjs", "start_collector")
fn start_collector_ffi() -> CollectorHandle

@external(erlang, "gleeunit_spock_ffi", "finish_collector")
@external(javascript, "./gleeunit_spock_ffi.mjs", "finish_collector")
fn finish_collector_ffi(handle: CollectorHandle) -> String

@external(erlang, "gleeunit_spock_ffi", "emit_init")
@external(javascript, "./gleeunit_spock_ffi.mjs", "emit_init")
fn emit_init_ffi(state_json: String) -> Nil

@external(erlang, "gleeunit_spock_ffi", "emit_step")
@external(javascript, "./gleeunit_spock_ffi.mjs", "emit_step")
fn emit_step_ffi(action: String, args_json: String, state_json: String) -> Nil

@external(erlang, "gleeunit_spock_ffi", "emit_observe")
@external(javascript, "./gleeunit_spock_ffi.mjs", "emit_observe")
fn emit_observe_ffi(state_json: String) -> Nil

@external(erlang, "gleeunit_spock_ffi", "run")
@external(javascript, "./gleeunit_spock_ffi.mjs", "run")
fn run_ffi(
  spock_bin: String,
  args: List(String),
  ndjson: String,
  timeout_ms: Int,
  expected_model: String,
) -> Result(Report, ProtocolError)
