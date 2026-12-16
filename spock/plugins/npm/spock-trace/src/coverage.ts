import type {
  CoverageRequirement,
  CoverageResult,
  CoverageSnapshot,
  CoverageTracker,
  TraceCoverageSummary,
  TraceReport,
} from "./types.js";

function actionMatches(observed: ReadonlySet<string>, wanted: string): boolean {
  if (observed.has(wanted)) return true;
  const suffix = `::${wanted}`;
  for (const name of observed) {
    if (name.endsWith(suffix)) return true;
  }
  return false;
}

function fieldObserved(
  observed: ReadonlySet<string>,
  specFields: ReadonlySet<string>,
  wanted: string,
): boolean {
  if (observed.has(wanted)) return true;
  const prefix = `${wanted}.`;
  let found = false;
  for (const field of specFields) {
    if (field.startsWith(prefix)) {
      found = true;
      if (!observed.has(field)) return false;
    }
  }
  return found;
}

function coverageNames(names: readonly string[], field: string): string[] {
  if (!Array.isArray(names)) {
    throw new TypeError("coverage." + field + " must be an array of strings");
  }
  const copy = [...names];
  if (copy.some((name) => typeof name !== "string")) {
    throw new TypeError("coverage." + field + " must contain only strings");
  }
  return copy;
}

function snapshotCoverage(summary: TraceCoverageSummary): TraceCoverageSummary {
  if (summary === null || typeof summary !== "object" || Array.isArray(summary)) {
    throw new TypeError("coverage must be an object");
  }
  return {
    actions: coverageNames(summary.actions, "actions"),
    leaf_actions: coverageNames(summary.leaf_actions, "leaf_actions"),
    missing_actions: coverageNames(summary.missing_actions, "missing_actions"),
    observed_fields: coverageNames(summary.observed_fields, "observed_fields"),
    spec_fields: coverageNames(summary.spec_fields, "spec_fields"),
    missing_fields: coverageNames(summary.missing_fields, "missing_fields"),
    stutters: summary.stutters,
  };
}

function checkedTotal(total: number, count: number, field: string): number {
  if (!Number.isSafeInteger(count) || count < 0 || !Number.isSafeInteger(total + count)) {
    throw new TypeError(field + " and its total must be nonnegative safe integers");
  }
  return total + count;
}

/** Create a suite-level coverage tracker that accumulates coverage across conforming traces. */
export function createCoverageTracker(): CoverageTracker {
  let traces = 0;
  let lines = 0;
  let stutters = 0;
  const actions = new Set<string>();
  const leafActions = new Set<string>();
  const fields = new Set<string>();
  const specFields = new Set<string>();

  return {
    record(report: TraceReport): void {
      // Read and validate the whole report contribution before granting any credit.
      const { states, coverage } = report;
      const cov = coverage === undefined ? undefined : snapshotCoverage(coverage);
      const nextTraces = checkedTotal(traces, 1, "traces");
      const nextLines = checkedTotal(lines, states, "states");
      const nextStutters = checkedTotal(stutters, cov === undefined ? 0 : cov.stutters, "coverage.stutters");

      traces = nextTraces;
      lines = nextLines;
      stutters = nextStutters;
      if (cov === undefined) return;
      for (const a of cov.actions) actions.add(a);
      for (const a of cov.leaf_actions) leafActions.add(a);
      for (const f of cov.observed_fields) fields.add(f);
      for (const f of cov.spec_fields) specFields.add(f);
    },

    snapshot(): CoverageSnapshot {
      return {
        traces,
        lines,
        stutters,
        actions: [...actions].sort(),
        leafActions: [...leafActions].sort(),
        fields: [...fields].sort(),
        specFields: [...specFields].sort(),
      };
    },

    check(req: CoverageRequirement): CoverageResult {
      const missingActions: string[] = [];
      if (req.requireAllActions) {
        for (const a of leafActions) {
          if (!actions.has(a)) missingActions.push(a);
        }
      }
      if (req.requireActions) {
        for (const wanted of req.requireActions) {
          if (!actionMatches(actions, wanted) && !missingActions.includes(wanted)) {
            missingActions.push(wanted);
          }
        }
      }

      const missingFields: string[] = [];
      if (req.requireAllFields) {
        for (const f of specFields) {
          if (!fields.has(f)) missingFields.push(f);
        }
      }
      if (req.requireFields) {
        for (const wanted of req.requireFields) {
          if (!fieldObserved(fields, specFields, wanted) && !missingFields.includes(wanted)) {
            missingFields.push(wanted);
          }
        }
      }

      const problems: string[] = [];
      if (traces === 0 && (req.requireAllActions || req.requireAllFields)) {
        problems.push("no conforming traces recorded (cannot verify requireAllActions/requireAllFields)");
      }
      if (missingActions.length > 0) {
        problems.push(`missing actions: ${missingActions.sort().join(", ")}`);
      }
      if (missingFields.length > 0) {
        problems.push(`missing fields: ${missingFields.sort().join(", ")}`);
      }
      if (req.maxStutters !== undefined && req.maxStutters !== null && stutters > req.maxStutters) {
        problems.push(`stutters ${stutters} exceeded maxStutters ${req.maxStutters}`);
      }

      return {
        ok: problems.length === 0,
        missingActions: missingActions.sort(),
        missingFields: missingFields.sort(),
        stutters,
        message:
          problems.length === 0
            ? `spock coverage ok (${actions.size}/${leafActions.size} actions, ${fields.size}/${specFields.size} fields, ${stutters} stutters)`
            : `spock coverage failed: ${problems.join("; ")}`,
      };
    },

    assertCoverage(req: CoverageRequirement): void {
      const res = this.check(req);
      if (!res.ok) {
        throw new Error(res.message);
      }
    },

    reset(): void {
      traces = 0;
      lines = 0;
      stutters = 0;
      actions.clear();
      leafActions.clear();
      fields.clear();
      specFields.clear();
    },
  };
}
