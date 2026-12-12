export { findSpockBinary } from "./binary.js";
export { withSpock } from "./mbt.js";
export {
  assertConforms,
  assertConformsSync,
  checkTrace,
  checkTraceSync,
  SpockConformanceError,
  type CheckTraceResult,
} from "./runner.js";
export {
  createSpockTrace,
  isSpockRecorder,
  normalizeTraceInput,
  toNdjson,
  validateTraceLine,
} from "./trace.js";
export type {
  CheckTraceOptions,
  FindBinaryOptions,
  MappedAction,
  SpockLocation,
  SpockRecorder,
  SpockStep,
  TearFailurePayload,
  TearTestLike,
  TearWorldLike,
  TraceArgs,
  TraceInput,
  TraceLine,
  TraceOutcome,
  TraceReport,
  TraceState,
  WithSpockOptions,
} from "./types.js";
