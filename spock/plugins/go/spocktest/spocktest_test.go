package spocktest_test

import (
	"context"
	"errors"
	"log/slog"
	"path/filepath"
	"testing"

	"github.com/leostera/spock/plugins/go/spocktest"
)

func stockLedgerSpec(t *testing.T) string {
	t.Helper()
	spec, err := filepath.Abs(filepath.Join("..", "..", "..", "examples", "stock_ledger.spock"))
	if err != nil {
		t.Fatal(err)
	}
	return spec
}

type warehouseState struct {
	Free int `json:"free"`
	Held int `json:"held"`
}

type warehouse struct {
	free       int
	held       int
	dropCredit bool
}

func (w *warehouse) snapshot() warehouseState { return warehouseState{Free: w.free, Held: w.held} }
func (w *warehouse) reserve()                 { w.free--; w.held++ }
func (w *warehouse) cancel() {
	w.held--
	if !w.dropCredit {
		w.free++
	}
}

func TestHealthyRunConforms(t *testing.T) {
	t.Parallel()
	w := &warehouse{free: 2}
	tr := spocktest.NewTrace()
	if err := tr.Init(w.snapshot()); err != nil {
		t.Fatal(err)
	}
	w.reserve()
	if err := tr.Step("reserve", w.snapshot()); err != nil {
		t.Fatal(err)
	}
	w.cancel()
	if err := tr.Step("cancel", w.snapshot()); err != nil {
		t.Fatal(err)
	}

	cov := spocktest.NewCoverageTracker()
	report := spocktest.AssertConforms(t, tr, stockLedgerSpec(t), spocktest.Options{
		Model:             "conserved",
		RequireAllActions: true,
		RequireAllFields:  true,
		MaxStutters:       spocktest.IntPtr(0),
		Coverage:          cov,
	})
	if report.Matched != 3 || report.States != 3 {
		t.Fatalf("expected 3/3 states, got %d/%d", report.Matched, report.States)
	}
	cov.AssertCoverage(t, spocktest.CoverageRequirement{
		RequireAllActions: true,
		RequireAllFields:  true,
		MaxStutters:       spocktest.IntPtr(0),
	})
}

func TestDroppedCreditDivergesAtLine3(t *testing.T) {
	t.Parallel()
	w := &warehouse{free: 2, dropCredit: true}
	tr := spocktest.NewTrace()
	_ = tr.Init(w.snapshot())
	w.reserve()
	_ = tr.Step("reserve", w.snapshot())
	w.cancel()
	_ = tr.Step("cancel", w.snapshot())

	report, err := spocktest.Check(context.Background(), tr, stockLedgerSpec(t), spocktest.Options{
		Model: "conserved",
	})
	if err != nil {
		t.Fatalf("unexpected protocol error: %v", err)
	}
	if report.ExitCode != spocktest.ExitDiverges || report.Outcome.Kind != "diverges" {
		t.Fatalf("expected exit 14/diverges, got %d/%s", report.ExitCode, report.Outcome.Kind)
	}
	if report.Outcome.Line == nil || *report.Outcome.Line != 3 {
		t.Fatalf("expected divergence at line 3, got %v", report.Outcome.Line)
	}
}

func TestLostUnitExpectDoesNotMaskInvariantViolation(t *testing.T) {
	t.Parallel()
	w := &warehouse{free: 2, dropCredit: true}
	tr := spocktest.NewTrace()
	_ = tr.Init(w.snapshot())
	w.reserve()
	_ = tr.Step("reserve", w.snapshot())
	w.cancel()
	_ = tr.Step("cancel", w.snapshot())

	report, err := spocktest.Check(context.Background(), tr, stockLedgerSpec(t), spocktest.Options{
		Model: "lost_unit",
	})
	if err != nil {
		t.Fatalf("unexpected protocol error: %v", err)
	}
	if report.ExitCode != spocktest.ExitInvariant || report.Outcome.Kind != "invariant" {
		t.Fatalf("expected exit 12/invariant, got %d/%s", report.ExitCode, report.Outcome.Kind)
	}
}

func TestCoverageGateFailure(t *testing.T) {
	t.Parallel()
	w := &warehouse{free: 2}
	tr := spocktest.NewTrace()
	_ = tr.Init(w.snapshot())
	w.reserve()
	_ = tr.Step("reserve", w.snapshot())

	report, err := spocktest.Check(context.Background(), tr, stockLedgerSpec(t), spocktest.Options{
		Model:             "conserved",
		RequireAllActions: true,
	})
	if err != nil {
		t.Fatalf("unexpected protocol error: %v", err)
	}
	if report.ExitCode != spocktest.ExitCoverage || report.Outcome.Kind != "coverage" {
		t.Fatalf("expected exit 16/coverage, got %d/%s", report.ExitCode, report.Outcome.Kind)
	}
}

func TestSnapshotImmunityAndMissingBinary(t *testing.T) {
	t.Parallel()
	state := map[string]int{"free": 2, "held": 0}
	tr := spocktest.NewTrace()
	if err := tr.Init(state); err != nil {
		t.Fatal(err)
	}
	state["free"] = 999
	raw, err := tr.NDJSON()
	if err != nil {
		t.Fatal(err)
	}
	if string(raw) != "{\"state\":{\"free\":2,\"held\":0}}\n" {
		t.Fatalf("state mutation leaked into trace: %s", string(raw))
	}

	_, err = spocktest.Check(context.Background(), tr, stockLedgerSpec(t), spocktest.Options{
		Model:    "conserved",
		SpockBin: "/nonexistent/spock-binary",
	})
	var protoErr *spocktest.ProtocolError
	if !errors.As(err, &protoErr) {
		t.Fatalf("expected ProtocolError for missing binary, got %T: %v", err, err)
	}
}

func TestExpectWithSlogLogger(t *testing.T) {
	t.Parallel()
	rec := spocktest.Expect(t, stockLedgerSpec(t), "conserved")
	log := rec.Logger()

	log.Info("init", "free", 2, "held", 0, "ignored_fn", func() {})
	log.Info("reserve", "free", 1, "held", 1)
	log.Info("cancel", "free", 2, "held", 0)
}

func TestExpectWithInitAndStructs(t *testing.T) {
	t.Parallel()
	rec := spocktest.Expect(
		t,
		stockLedgerSpec(t),
		"conserved",
		spocktest.WithInit(warehouseState{Free: 2, Held: 0}),
	)

	rec.Step("reserve", warehouseState{Free: 1, Held: 1})
	rec.Step("cancel", warehouseState{Free: 2, Held: 0})
}

func TestExpectActionOnlyFieldsFalse(t *testing.T) {
	t.Parallel()
	rec := spocktest.Expect(
		t,
		stockLedgerSpec(t),
		"conserved",
		spocktest.WithFields(false),
	)
	log := rec.Logger()

	log.Info("start", "extra", "ignored")
	log.Info("reserve", "extra", 123)
	log.Info("cancel", "extra", true)
}

func TestExpectPartialOptOut(t *testing.T) {
	t.Parallel()
	rec := spocktest.Expect(t, stockLedgerSpec(t), "conserved", spocktest.Partial())

	rec.Init(warehouseState{Free: 2, Held: 0})
	rec.Step("reserve", warehouseState{Free: 1, Held: 1})
}

func TestExpectWithSlogMapper(t *testing.T) {
	t.Parallel()
	rec := spocktest.Expect(
		t,
		stockLedgerSpec(t),
		"conserved",
		spocktest.WithInit(warehouseState{Free: 2, Held: 0}),
		spocktest.WithSlogMapper(func(r slog.Record) (string, string, any, bool) {
			switch r.Message {
			case "reserved a unit":
				return "step", "reserve", warehouseState{Free: 1, Held: 1}, true
			case "cancelled reservation":
				return "step", "cancel", warehouseState{Free: 2, Held: 0}, true
			default:
				return "", "", nil, false
			}
		}),
	)
	log := rec.Logger()
	log.Info("unrelated startup noise")
	log.Info("reserved a unit")
	log.Info("cancelled reservation")
}

func TestExpectWithDefaultLogger(t *testing.T) {
	spocktest.Expect(t, stockLedgerSpec(t), "conserved", spocktest.WithDefaultLogger())

	slog.Info("init", "free", 2, "held", 0)
	slog.Info("reserve", "free", 1, "held", 1)
	slog.Info("cancel", "free", 2, "held", 0)
}
