import Stores
import CertificateTree

namespace F0029.Stores
open Pipeline

elab "store_tree%" : term => Certificate.quoteTree requests.model 10000

set_option maxHeartbeats 48000000 in
def certificate : VTree := store_tree%

#guard certificate.toList.length == 2641
#print axioms certificate
end F0029.Stores
