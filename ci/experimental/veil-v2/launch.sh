#!/usr/bin/env bash
set -euo pipefail
umask 077

[[ "$VEIL_MODE" == stock || "$VEIL_MODE" == source-only ]]

[[ "$GITHUB_ACTIONS" == true && "$RUNNER_ENVIRONMENT" == github-hosted ]]
[[ "$GITHUB_REPOSITORY" == vrai-lang/vrai && "$GITHUB_EVENT_NAME" == workflow_dispatch ]]
if [[ $# == 0 ]]; then
  [[ "$GITHUB_REF" == refs/heads/main && "$GITHUB_REF_PROTECTED" == true ]]
  driver=runner.py
  memory=12884901888
elif [[ $# == 1 && "$1" == inventory ]]; then
  [[ "$VEIL_MODE" == source-only ]]
  case "$GITHUB_JOB" in
    compare) [[ "$GITHUB_REF" == refs/heads/codex/veil-strict-eqdef ]] ;;
    inventory|observer) [[ "$GITHUB_REF" == refs/heads/codex/veil-recovery ]] ;;
    *) exit 1 ;;
  esac
  [[ "$RECOVERY_HEAD" =~ ^[0-9a-f]{40}$ && "$RECOVERY_HEAD" == "$GITHUB_SHA" ]]
  driver=replay.py
  memory=5368709120
else
  exit 1
fi
[[ "$RUNNER_OS" == Linux && "$RUNNER_ARCH" == X64 ]]
[[ "$GITHUB_RUN_ID" =~ ^[0-9]+$ && "$GITHUB_RUN_ATTEMPT" =~ ^[0-9]+$ ]]
[[ "$(git rev-parse HEAD)" == "$GITHUB_SHA" ]]
[[ "$(id -u)" != 0 && "$(id -g)" != 0 ]]
unit="veil-v2-$GITHUB_RUN_ID-$GITHUB_RUN_ATTEMPT"
work="$RUNNER_TEMP/$unit"
mkdir "$work"
# Only the service manager sets resource policy. All preparation and checks
# run as the calling user with an empty capability set and no privilege gain.
# The shell opens this log as the runner, before entering the service manager.
exec </dev/null >"$work/service.log" 2>&1
if [[ "$driver" == replay.py ]]; then
  exec 2>"$work/service.stderr"
fi
exec sudo -n /usr/bin/systemd-run --quiet --wait --pipe --collect --service-type=exec \
  --unit="$unit.service" --uid="$(id -u)" --gid="$(id -g)" --working-directory="$work" \
  -p MemoryAccounting=yes -p MemoryMax="$memory" -p MemorySwapMax=0 \
  -p RuntimeMaxSec=18000 -p TimeoutStopSec=30 -p KillMode=control-group -p OOMPolicy=kill \
  -p NoNewPrivileges=yes -p CapabilityBoundingSet= -p ProtectControlGroups=yes \
  -p ProtectSystem=strict -p ReadWritePaths="$work" -p PrivateTmp=yes \
  /usr/bin/env -i PATH=/usr/bin:/bin LANG=C.UTF-8 HOME="$work" VEIL_MODE="$VEIL_MODE" \
  GITHUB_ACTIONS="$GITHUB_ACTIONS" RUNNER_ENVIRONMENT="$RUNNER_ENVIRONMENT" \
  GITHUB_REF="$GITHUB_REF" GITHUB_REF_PROTECTED="$GITHUB_REF_PROTECTED" \
  GITHUB_REPOSITORY="$GITHUB_REPOSITORY" GITHUB_EVENT_NAME="$GITHUB_EVENT_NAME" \
  GITHUB_RUN_ID="$GITHUB_RUN_ID" GITHUB_RUN_ATTEMPT="$GITHUB_RUN_ATTEMPT" \
  GITHUB_SHA="$GITHUB_SHA" RECOVERY_HEAD="${RECOVERY_HEAD:-}" GITHUB_JOB="$GITHUB_JOB" \
  /usr/bin/python3 -I -B "$PWD/$driver"
