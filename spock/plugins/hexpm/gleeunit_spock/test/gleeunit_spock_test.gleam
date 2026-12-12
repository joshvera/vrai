import gleeunit
import gleeunit_spock.{Coverage, Diverges, Invariant, ProtocolError} as spock

const spec_path = "../../../examples/stock_ledger.spock"

pub fn main() -> Nil {
  gleeunit.main()
}

type Ledger {
  Ledger(free: Int, held: Int)
}

fn snapshot(l: Ledger) {
  [#("free", spock.int(l.free)), #("held", spock.int(l.held))]
}

fn ledger_new(free: Int) -> Ledger {
  let l = Ledger(free: free, held: 0)
  spock.emit_init(snapshot(l))
  l
}

fn ledger_reserve(l: Ledger) -> Ledger {
  let next = Ledger(free: l.free - 1, held: l.held + 1)
  spock.emit_step("reserve", snapshot(next))
  next
}

fn ledger_cancel(l: Ledger) -> Ledger {
  let next = Ledger(free: l.free + 1, held: l.held - 1)
  spock.emit_step("cancel", snapshot(next))
  next
}

pub fn use_expect_passes_strict_defaults_test() {
  use <- spock.expect(spec_path, model: "conserved")

  let _ =
    ledger_new(2)
    |> ledger_reserve()
    |> ledger_cancel()
  Nil
}

pub fn use_expect_with_partial_opt_out_test() {
  let opts = spock.defaults() |> spock.with_model("conserved") |> spock.partial()
  use <- spock.expect_with(spec_path, opts)

  let _ =
    ledger_new(2)
    |> ledger_reserve()
  Nil
}

pub fn dropped_credit_diverges_at_line_3_test() {
  let trace =
    spock.new()
    |> spock.init([#("free", spock.int(2)), #("held", spock.int(0))])
    |> spock.step("reserve", [#("free", spock.int(1)), #("held", spock.int(1))])
    |> spock.step("cancel", [#("free", spock.int(1)), #("held", spock.int(0))])

  let opts = spock.defaults() |> spock.with_model("conserved") |> spock.partial()
  let assert Ok(report) = spock.check(trace, spec_path, opts)
  assert report.exit_code == 14
  assert report.outcome == Diverges(3)
  assert report.matched == 2
}

pub fn strict_default_catches_partial_coverage_test() {
  let trace =
    spock.new()
    |> spock.init([#("free", spock.int(2)), #("held", spock.int(0))])
    |> spock.step("reserve", [#("free", spock.int(1)), #("held", spock.int(1))])

  let opts = spock.defaults() |> spock.with_model("conserved")
  let assert Ok(report) = spock.check(trace, spec_path, opts)
  assert report.exit_code == 16
  let assert Coverage(_) = report.outcome
}

pub fn lost_unit_expect_does_not_mask_invariant_violation_test() {
  let trace =
    spock.new()
    |> spock.init([#("free", spock.int(2)), #("held", spock.int(0))])
    |> spock.step("reserve", [#("free", spock.int(1)), #("held", spock.int(1))])
    |> spock.step("cancel", [#("free", spock.int(1)), #("held", spock.int(0))])

  let opts = spock.defaults() |> spock.with_model("lost_unit") |> spock.partial()
  let assert Ok(report) = spock.check(trace, spec_path, opts)
  assert report.exit_code == 12
  let assert Invariant(_, 3) = report.outcome
}

pub fn missing_binary_returns_protocol_error_test() {
  let trace =
    spock.new()
    |> spock.init([#("free", spock.int(2)), #("held", spock.int(0))])

  let opts =
    spock.defaults()
    |> spock.with_model("conserved")
    |> spock.with_spock_bin("/nonexistent/spock-binary")
  let assert Error(ProtocolError(_)) = spock.check(trace, spec_path, opts)
}
