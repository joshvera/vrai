import Observe

-- #550 already shares the flattened suffix. Reproduce the same missing
-- key on the root of a simple conditional, where both layouts work alone.
def share : Independence.Recording := fun g st => Id.run do
  let some file := g.files.head? | return st
  let some (Surface.Item.impl d) := file.ast.items[1]? | return st
  let some f := d.items.head? | return st
  let Surface.Block.mk [] e _ := f.body | return st
  let b := ("Box<Bool>::pick_value", 0, e.sp.lo, e.sp.hi)
  let i := ("Box<Int>::pick_value", 0, e.sp.lo, e.sp.hi)
  let some t := st.monoTy.get? i | return st
  if !st.monoTy.contains b then return st
  return { st with monoTy := (st.monoTy.erase b).erase i,
                   tyAt := st.tyAt.insert (0, e.sp.lo, e.sp.hi) t }

#eval Independence.run share
