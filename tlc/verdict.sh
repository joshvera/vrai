# Sourced by tlc/run.sh and tlc/differential.sh.
# tlccert_verdict CMD...: runs tlccert and prints "pass", "fail" or "error: OUTPUT". A negative
# test must see "fail": a file tlccert cannot load is not a certificate the check refused.
tlccert_verdict() {
  local o
  o=$("$@" 2>&1) || true
  case "$o" in
    *": pass"*) echo pass ;;
    *": fail ("*) echo fail ;;
    *) echo "error: $(printf %s "$o" | tail -c 200)" ;;
  esac
}

# expect_refused NAME WHAT CMD...: fails the run (failed=1) unless tlccert refuses.
expect_refused() {
  local name=$1 what=$2 v
  shift 2
  v=$(tlccert_verdict "$@")
  case "$v" in
    pass) echo "$name: $what passed tlccert"; failed=1 ;;
    fail) echo "$name: $what fails tlccert" ;;
    *) echo "$name: $what: tlccert did not check it ($v)"; failed=1 ;;
  esac
}
