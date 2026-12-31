import Test262FunctionProxyMetadataPlan

/-! The successful run carries the checked trap order and the receiver used by each assertion. The two operator accesses read the resulting wrapper. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionProxyMetadata
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.BoundMetadata (Slot)
open BoundProperties (lengthKey nameKey)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

def Observed (p : Header) (u : History) :=
  ∃ i s t, BoundTransport.Bound (operations p.traps) 10 0 world (.normal i,s) ∧
    s.extra = order ∧
    Get noCall s i nameKey (.object i) 4 (.normal (.primitive p.name),t) ∧
    Get noCall t i lengthKey (.object i) 4 (.normal (.primitive p.length),u)

theorem observed {p u} (ok : exercise p = some u) : Observed p u := by
  obtain ⟨⟨tag,s⟩,bound,rest⟩ := Assign.bind_some_iff.mp ok
  cases tag with
  | normal i =>
    obtain ⟨yes,next⟩ := DescriptorScripts.guard_then.mp rest
    obtain ⟨t,name,len⟩ := Assign.bind_some_iff.mp next
    exact ⟨i,s,t,BoundTransport.bind_iff.mp bound,of_decide_eq_true yes,inspected name,inspected len⟩
  | _ => cases rest

def Initial :=
  eligible world 10 = true ∧
  picked 4 "prototype" 1 ∧ picked 1 "bind" 2 ∧ picked 2 "call" 3 ∧
  picked 7 "getOwnPropertyDescriptor" 8 ∧ picked 7 "get" 9 ∧
  Proxies.Forward.Dispatched proxies protoLookup direct noProtoTrap 2 world 10
    (.normal (some 1),record world .proto)

theorem ready : Initial := by
  obtain ⟨_,_,_,a,b,c,d,e,f⟩ := borrowed
  exact ⟨a,b,c,d,e,f,from_target⟩

end JsProof.Test262.FunctionProxyMetadata
