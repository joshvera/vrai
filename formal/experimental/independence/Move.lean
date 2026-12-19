import Observe

#eval Independence.run fun _ st =>
  if !st.callables.contains "Box<Int>::pick_value" then st else
    let moved := st.monoWant.toList.foldl (fun table (site, ty) =>
      let (k, u, lo, hi) := site
      if k != "Box<Nat>::pick_value" then table else
        (table.erase site).insert ("Box<Int>::pick_value", u, lo, hi) ty) st.monoWant
    { st with monoWant := moved }
