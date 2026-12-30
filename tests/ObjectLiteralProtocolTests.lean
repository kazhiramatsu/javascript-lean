import ObjectLiteralProtocolResult
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 4000000

namespace JsProof.Objects.LiteralProtocol.Tests
open LiteralCursor (heap)
open Values (Text)

def tag : Text := Tagging.ascii "[object Object]"

theorem ordinary : check .valueMethod [3] [3] tag = true := by kernel_rfl

theorem direct : check .stringMethod [3,4,3] [3] [49,4,49] = true := by kernel_rfl

theorem no_hits : check .valueMethod [3,4] [5] [3,4] = true := by kernel_rfl

theorem repeated : check .valueMethod [3] [] (tag ++ [3] ++ tag) = true := by kernel_rfl

theorem denied_call : check .valueMethod [3] [3] [49] = false := by kernel_rfl

theorem denied_fallback : check .stringMethod [3] [3] tag = false := by kernel_rfl

theorem events_order :
    events .valueMethod [3] [3] 5 [0] [] =
      [.inherited 5,.arrow 5 [text [3],.primitive (.number (.ofNat 0)),text [3]]] := by kernel_rfl

theorem stale_receiver :
    invoke .stringMethod start (.object 4) (.object 3) [] = none := by kernel_rfl

theorem incorrect_index :
    invoke .valueMethod start (.object 6) (.object 5) [] = none := by kernel_rfl

theorem extra_argument :
    applyReplace [3] (heap 0 [] ()) (.object 13) (.object 0) [text [3],text [4],.undef] =
      none := by kernel_rfl

theorem override_empty_flags :
    Strings.Protocol.run .es2025 (custom [4]) (plain [5] [9]) (overrideTable []) =
      some (.normal (some (text [4])),overrideTable []) := by kernel_rfl

theorem replace_all_requires_global :
    Strings.Protocol.run .es2025 (custom [4]) attempt (overrideTable []) =
      some (.typeError,overrideTable []) := by kernel_rfl

theorem native_failure :
    Strings.Protocol.run .es2025 guardNative attempt (home .foreignRealm) =
      some (.typeError,home .foreignRealm) := by kernel_rfl

theorem ordinary_success :
    (Strings.Protocol.run .es2025 (LiteralProtocol.direct [3]) (plain [3,5,3] [8])
      (heap 0 [] Home.foreignRealm)).map Prod.fst =
      some (.normal (some (text [8,5,8]))) := by kernel_rfl

#print axioms JsProof.Objects.LiteralProtocol.Tests.ordinary
#print axioms JsProof.Objects.LiteralProtocol.Tests.direct
#print axioms JsProof.Objects.LiteralProtocol.Tests.no_hits
#print axioms JsProof.Objects.LiteralProtocol.Tests.repeated
#print axioms JsProof.Objects.LiteralProtocol.Tests.denied_call
#print axioms JsProof.Objects.LiteralProtocol.Tests.denied_fallback
#print axioms JsProof.Objects.LiteralProtocol.Tests.events_order
#print axioms JsProof.Objects.LiteralProtocol.Tests.stale_receiver
#print axioms JsProof.Objects.LiteralProtocol.Tests.incorrect_index
#print axioms JsProof.Objects.LiteralProtocol.Tests.extra_argument
#print axioms JsProof.Objects.LiteralProtocol.Tests.override_empty_flags
#print axioms JsProof.Objects.LiteralProtocol.Tests.replace_all_requires_global
#print axioms JsProof.Objects.LiteralProtocol.Tests.native_failure
#print axioms JsProof.Objects.LiteralProtocol.Tests.ordinary_success

end JsProof.Objects.LiteralProtocol.Tests
