import Cateye

namespace TypeStructure
structure Dispatch where
  sku : Nat
  available : Nat

structure DependentRecord where
  size : Nat
  values : Fin size
end TypeStructure

#cateye TypeStructure to ".cateye/type-structure-test.json"
