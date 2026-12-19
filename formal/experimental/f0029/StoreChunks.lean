import StoreTree
import CertificateChunks

namespace F0029.Stores
open Pipeline

elab "check_requests" : tactic => Certificate.certify requests.model certificate

set_option maxHeartbeats 320000000 in
theorem closed : checkTree requests.model certificate = true := by
  check_requests

/-- A typed translation, the exact requested policy and unbounded safety
of the checked model and its resolved source. -/
theorem three_keys_safe :
    Translated requests [("Key",["A","B","C"]),("Val",["X","Y","Z"])] [] ∧
    Safe requests.model ∧ requests.source.safe := by
  have safe := checkTree_sound _ _ closed
  exact ⟨three_keys,safe,requests.safe_iff.mp safe⟩

#print axioms closed
#print axioms three_keys_safe
end F0029.Stores
