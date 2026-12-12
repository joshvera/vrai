import Foundation
import Logging
import SpockLogging
import SpockTrace
import XCTest
import XCTestSpock

final class XCTestSpockTests: XCTestCase {
    private struct WarehouseState: Encodable, Sendable {
        let free: Int
        let held: Int
    }

    private struct Warehouse {
        var free: Int
        var held: Int = 0
        let dropCredit: Bool
        var logger: Logger?

        init(free: Int, dropCredit: Bool = false, logger: Logger? = nil) {
            self.free = free
            self.dropCredit = dropCredit
            self.logger = logger
            logger?.info(
                "init",
                metadata: [
                    "free": .stringConvertible(free),
                    "held": .stringConvertible(held),
                ]
            )
        }

        var snapshot: WarehouseState { WarehouseState(free: free, held: held) }

        mutating func reserve() {
            free -= 1
            held += 1
            logger?.info(
                "reserve",
                metadata: [
                    "free": .stringConvertible(free),
                    "held": .stringConvertible(held),
                ]
            )
        }

        mutating func cancel() {
            held -= 1
            if !dropCredit { free += 1 }
            logger?.info(
                "cancel",
                metadata: [
                    "free": .stringConvertible(free),
                    "held": .stringConvertible(held),
                ]
            )
        }
    }

    private var specPath: String {
        URL(fileURLWithPath: #filePath)
            .deletingLastPathComponent()
            .deletingLastPathComponent()
            .deletingLastPathComponent()
            .deletingLastPathComponent()
            .deletingLastPathComponent()
            .deletingLastPathComponent()
            .appendingPathComponent("examples/stock_ledger.spock")
            .path
    }

    // MARK: - XCTestCase.spockExpect + teardown auto-check

    func testSpockExpectConformsViaSwiftLog() {
        let rec = spockExpect(specPath, model: "conserved")

        var w = Warehouse(free: 2, logger: rec.logger(label: "warehouse"))
        w.reserve()
        w.cancel()
    }

    func testSpockExpectPartialOptOut() {
        let rec = spockExpect(specPath, model: "conserved", partial: true)

        var w = Warehouse(free: 2, logger: rec.logger(label: "warehouse"))
        w.reserve()
    }

    func testSpockExpectActionOnlyMode() {
        let rec = spockExpect(
            specPath,
            model: "conserved",
            initialState: WarehouseState(free: 2, held: 0),
            fields: false
        )
        rec.step("reserve")
        rec.step("cancel")
    }

    func testSpockExpectPreSeededInitialState() {
        let rec = spockExpect(
            specPath,
            model: "conserved",
            initialState: WarehouseState(free: 2, held: 0)
        )
        rec.step("reserve", state: WarehouseState(free: 1, held: 1))
        rec.step("cancel", state: WarehouseState(free: 2, held: 0))
    }

    // MARK: - Scoped withRecorder (sync & async + @TaskLocal)

    func testWithRecorderSyncAndTaskLocal() throws {
        let report = try SpockTrace.withRecorder(spec: specPath, model: "conserved") { _ in
            SpockTrace.emitInit(WarehouseState(free: 2, held: 0))
            SpockTrace.emitStep("reserve", state: WarehouseState(free: 1, held: 1))
            SpockTrace.emitStep("cancel", state: WarehouseState(free: 2, held: 0))
        }
        XCTAssertTrue(report.matches)
        XCTAssertEqual(report.matched, 3)
        XCTAssertEqual(report.states, 3)

        // Inline partial opt-out works identically to spockExpect.
        let partialReport = try SpockTrace.withRecorder(spec: specPath, model: "conserved", partial: true) { rec in
            rec.recordInit(WarehouseState(free: 2, held: 0))
            rec.step("reserve", state: WarehouseState(free: 1, held: 1))
        }
        XCTAssertTrue(partialReport.matches)
    }

    func testExplicitCheckPreventsDoubleTeardownCheck() throws {
        let rec = spockExpect(specPath, model: "conserved")
        rec.recordInit(WarehouseState(free: 2, held: 0))
        rec.step("reserve", state: WarehouseState(free: 1, held: 1))
        // Intentionally diverge, inspect report explicitly, and confirm teardown won't fail the test.
        rec.step("cancel", state: WarehouseState(free: 1, held: 0))
        let report = try rec.check()
        XCTAssertEqual(report.outcome, .diverges(line: 3))
        XCTAssertTrue(rec.hasBeenChecked)
    }

    func testSwiftLogCoerceScalarStrings() {
        let rec = spockExpect(specPath, model: "conserved")
        let log = rec.logger(label: "interp", coerceScalarStrings: true)
        log.info("init", metadata: ["free": "2", "held": "0"])
        log.info("reserve", metadata: ["free": "1", "held": "1"])
        log.info("cancel", metadata: ["free": "2", "held": "0"])
    }

    func testWithRecorderAsyncAndTaskLocal() async throws {
        let report = try await SpockTrace.withRecorder(spec: specPath, model: "conserved") { _ in
            SpockTrace.emitInit(WarehouseState(free: 2, held: 0))
            await Task.yield()
            SpockTrace.emitStep("reserve", state: WarehouseState(free: 1, held: 1))
            await Task.yield()
            SpockTrace.emitStep("cancel", state: WarehouseState(free: 2, held: 0))
        }
        XCTAssertTrue(report.matches)
        XCTAssertEqual(report.matched, 3)
    }

    // MARK: - Strict defaults & rich failure diagnostics

    func testHealthyRunConformsWithCoverageTracker() throws {
        var w = Warehouse(free: 2)
        let trace = try Trace(initialState: w.snapshot)
        w.reserve()
        try trace.step("reserve", state: w.snapshot, args: [])
        w.cancel()
        try trace.step("cancel", state: w.snapshot, args: [])

        let tracker = CoverageTracker()
        let report = XCTAssertConformsToSpec(
            trace,
            spec: specPath,
            model: "conserved",
            options: ExpectOptions(coverage: tracker)
        )
        XCTAssertEqual(report?.matched, 3)
        XCTAssertEqual(report?.states, 3)
        XCTAssertSpockCoverage(tracker)
    }

    func testDroppedCreditDivergesWithRichDiagnostics() throws {
        var w = Warehouse(free: 2, dropCredit: true)
        let trace = try Trace(initialState: w.snapshot)
        w.reserve()
        try trace.step("reserve", state: w.snapshot, args: [])
        w.cancel()
        try trace.step("cancel", state: w.snapshot, args: [])

        let report = try SpockTrace.check(trace, spec: specPath, options: Options(model: "conserved"))
        XCTAssertEqual(report.exitCode, 14)
        XCTAssertEqual(report.outcome, .diverges(line: 3))
        XCTAssertEqual(report.matched, 2)
        XCTAssertFalse(report.misses.isEmpty)
        XCTAssertEqual(report.behavior.count, 2)

        let summary = report.summary
        XCTAssertTrue(summary.contains("why:"), "expected why: block in summary:\n\(summary)")
        XCTAssertTrue(summary.contains("free: spec expects 2, observed 1"), "expected diff in summary:\n\(summary)")
        XCTAssertTrue(summary.contains("trace:"), "expected trace: block in summary:\n\(summary)")
        XCTAssertTrue(summary.contains("diverges here"), "expected diverges marker in summary:\n\(summary)")

        XCTAssertThrowsError(
            try SpockTrace.assertConforms(trace, spec: specPath, model: "conserved")
        ) { error in
            guard let conf = error as? SpockConformanceError else {
                return XCTFail("expected SpockConformanceError, got \(error)")
            }
            XCTAssertTrue(conf.message.contains("why:"))
        }
    }

    func testLostUnitExpectDoesNotMaskInvariantViolation() throws {
        var w = Warehouse(free: 2, dropCredit: true)
        let trace = try Trace(initialState: w.snapshot)
        w.reserve()
        try trace.step("reserve", state: w.snapshot, args: [])
        w.cancel()
        try trace.step("cancel", state: w.snapshot, args: [])

        let report = try SpockTrace.check(trace, spec: specPath, options: Options(model: "lost_unit"))
        XCTAssertEqual(report.exitCode, 12)
        guard case .invariant(let name, let line) = report.outcome else {
            return XCTFail("expected invariant violation, got \(report.outcome)")
        }
        XCTAssertEqual(name, "State::conservation")
        XCTAssertEqual(line, 3)

        let summary = report.summary
        XCTAssertTrue(summary.contains("trace:"), "expected trace: block in summary:\n\(summary)")
        XCTAssertTrue(summary.contains("<-- invariant violated"), "expected invariant marker:\n\(summary)")
    }

    func testStrictCoverageGateFailureIncludesHint() throws {
        let recorder = SpockRecorder(spec: specPath, options: ExpectOptions(model: "conserved"))
        recorder.recordInit(WarehouseState(free: 2, held: 0))
        recorder.step("reserve", state: WarehouseState(free: 1, held: 1))

        let report = try recorder.check()
        XCTAssertEqual(report.exitCode, 16)
        guard case .coverage(let errors) = report.outcome else {
            return XCTFail("expected coverage failure, got \(report.outcome)")
        }
        XCTAssertFalse(errors.isEmpty)
        let summary = report.summary
        XCTAssertTrue(summary.contains("coverage errors:"), summary)
        XCTAssertTrue(summary.contains("hint:"), summary)
        XCTAssertTrue(summary.contains("partial: true"), summary)
    }

    // MARK: - SwiftLog value semantics, prose mapper & sanitization

    func testSwiftLogHandlerValueSemanticsAndCustomMapper() throws {
        let recorder = SpockRecorder(spec: specPath, options: ExpectOptions(model: "conserved"))
        var logger1 = recorder.logger(label: "svc", level: .debug) { rec in
            switch rec.message {
            case "Ledger booted":
                return .initState(rec.jsonMetadata)
            case "Reserved one unit":
                return .step(action: "reserve", state: rec.jsonMetadata)
            case "Canceled reservation":
                return .step(action: "cancel", state: rec.jsonMetadata)
            default:
                return nil
            }
        }
        logger1[metadataKey: "ignored"] = nil

        var logger2 = logger1
        logger2.logLevel = .error
        logger2[metadataKey: "extra"] = "only-on-2"

        XCTAssertEqual(logger1.logLevel, .debug)
        XCTAssertEqual(logger2.logLevel, .error)
        XCTAssertNil(logger1[metadataKey: "extra"])
        XCTAssertEqual(logger2[metadataKey: "extra"], "only-on-2")

        logger1.info("Unrelated noise that mapper ignores")
        logger1.info("Ledger booted", metadata: ["free": .stringConvertible(2), "held": .stringConvertible(0)])
        logger1.info("Reserved one unit", metadata: ["free": .stringConvertible(1), "held": .stringConvertible(1)])
        logger1.info("Canceled reservation", metadata: ["free": .stringConvertible(2), "held": .stringConvertible(0)])

        let report = try recorder.verify()
        XCTAssertTrue(report.matches)
    }

    func testJSONValueAutoSanitization() throws {
        let closure: () -> Void = {}
        let dict: [String: Any] = [
            "flag": true,
            "count": 42,
            "nan": Double.nan,
            "inf": Double.infinity,
            "closure": closure,
            "label": "ok",
            "nested": ["x": 1, "bad": Double.nan] as [String: Any],
        ]
        let sanitized = JSONValue.sanitizeDictionary(dict)
        XCTAssertEqual(sanitized["flag"], .bool(true))
        XCTAssertEqual(sanitized["count"], .int(42))
        XCTAssertEqual(sanitized["label"], .string("ok"))
        XCTAssertNil(sanitized["nan"])
        XCTAssertNil(sanitized["inf"])
        XCTAssertNil(sanitized["closure"])
        XCTAssertEqual(sanitized["nested"], .object(["x": .int(1)]))
    }

    func testConcurrentLoggersAreIsolatedAndThreadSafe() async throws {
        let spec = specPath
        try await withThrowingTaskGroup(of: Report.self) { group in
            for _ in 0..<8 {
                group.addTask {
                    try SpockTrace.withRecorder(spec: spec, model: "conserved") { rec in
                        var w = Warehouse(free: 2, logger: rec.logger(label: "parallel"))
                        w.reserve()
                        w.cancel()
                    }
                }
            }
            var completed = 0
            for try await report in group {
                XCTAssertTrue(report.matches)
                completed += 1
            }
            XCTAssertEqual(completed, 8)
        }
    }

    func testMissingBinaryThrowsProtocolError() throws {
        let trace = try Trace(initialState: WarehouseState(free: 2, held: 0))
        XCTAssertThrowsError(
            try SpockTrace.check(
                trace,
                spec: specPath,
                options: Options(model: "conserved", spockBin: "/nonexistent/spock-binary")
            )
        ) { error in
            XCTAssertTrue(error is SpockProtocolError)
        }
    }
}
