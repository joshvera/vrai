import assert from "node:assert/strict";
import childProcess from "node:child_process";
import { syncBuiltinESMExports } from "node:module";
import { test } from "node:test";

import { assertConforms, checkTrace, createCoverageTracker, createTrace } from "../dist/esm/index.js";

const give = {
  actions: ["S::give"],
  leaf_actions: ["S::take", "S::give"],
  missing_actions: ["S::take"],
  observed_fields: ["acct.y"],
  spec_fields: ["acct.x", "acct.y"],
  missing_fields: ["acct.x"],
  stutters: 1,
};
const take = {
  ...give,
  actions: ["S::take"],
  missing_actions: ["S::give"],
  observed_fields: ["acct.x"],
  missing_fields: ["acct.y"],
  stutters: 0,
};
const all = { requireAllActions: true, requireAllFields: true };
const named = { requireActions: ["take"], requireFields: ["acct.x"] };

// Substitute only the process that reads the trace and writes a matching JSON report.
async function replay(run, coverage, action, summary) {
  const trace = createTrace({ n: 0 }).step(action, { n: 1 });
  const report = {
    version: 1, spec: "probe.spock", model: "M", trace: "-", outcome: { kind: "matches" },
    states: 2, matched: 2, most: 1, generated: 4, seconds: 0.1, behavior: [],
    coverage: summary,
  };
  const spawn = childProcess.spawn;
  childProcess.spawn = (bin, args, options) => {
    assert.equal(bin, process.execPath);
    assert.equal(args[0], "trace");
    const peer = 'process.stdin.on("end", () => process.stdout.write(process.argv[1])).resume()';
    return spawn(bin, ["-e", peer, JSON.stringify(report)], options);
  };
  syncBuiltinESMExports();
  try {
    return await run(trace, report.spec, { model: "M", partial: true, coverage, spockBin: process.execPath });
  } finally {
    childProcess.spawn = spawn;
    syncBuiltinESMExports();
  }
}

function assertMissingTake(coverage) {
  const result = coverage.check(all);
  assert.equal(result.ok, false);
  assert.deepEqual(result.missingActions, ["S::take"]);
  assert.deepEqual(result.missingFields, ["acct.x"]);
  assert.throws(() => coverage.assertCoverage(all));
  assert.throws(() => coverage.assertCoverage(named));
}

for (const run of [checkTrace, assertConforms]) {
  test(run.name + " leaves prior coverage intact when a matching report lacks spec_fields", async () => {
    const coverage = createCoverageTracker();
    await replay(run, coverage, "give", give);
    assertMissingTake(coverage);
    const before = coverage.snapshot();
    const malformed = { ...take };
    delete malformed.spec_fields;

    await assert.rejects(replay(run, coverage, "take", malformed), TypeError);
    assert.deepEqual(coverage.snapshot(), before);
    assertMissingTake(coverage);
  });

  test(run.name + " accepts additive coverage fields and credits the second trace", async () => {
    const coverage = createCoverageTracker();
    await replay(run, coverage, "give", give);
    assertMissingTake(coverage);
    await replay(run, coverage, "take", { ...take, diagnostic: false });
    coverage.assertCoverage(all);
    coverage.assertCoverage(named);
    assert.deepEqual(coverage.snapshot(), {
      traces: 2, lines: 4, stutters: 1,
      actions: ["S::give", "S::take"], leafActions: ["S::give", "S::take"],
      fields: ["acct.x", "acct.y"], specFields: ["acct.x", "acct.y"],
    });
  });

  test(run.name + " counts a trace with omitted coverage without adding inventory", async () => {
    const coverage = createCoverageTracker();
    await replay(run, coverage, "give", give);
    const before = coverage.snapshot();
    await replay(run, coverage, "take", undefined);
    assert.deepEqual(coverage.snapshot(), { ...before, traces: 2, lines: 4 });
    assertMissingTake(coverage);
  });
}
