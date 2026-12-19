import Observe

#eval Independence.run fun _ st =>
  if !st.callables.contains "Box<Int>::pick_value" then st else
    { st with monoWant := st.monoWant.filter fun (k, _, _, _) _ => k != "Box<Nat>::pick_value" }
