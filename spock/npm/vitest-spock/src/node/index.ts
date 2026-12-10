export * from "../index.js";
export { findSpockBinary, type FindBinaryOptions } from "./binary.js";
export { setupNodeSpock, spock, type SpockPluginOptions } from "./plugin.js";
export {
  createNodeTransport,
  runSpockCheck,
  runSpockProve,
  runSpockTrace,
  type CheckCommandOptions,
  type NodeRunnerOptions,
  type ProveCommandOptions,
  type SpockCliJsonReport,
} from "./runner.js";
