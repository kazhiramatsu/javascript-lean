import FlowFunctionNewProbe

/-!
The saved data sentinel is read after the property helper. The
prototype scenario then removes the temporary interceptor. In both
branches the exact heap and the entire callback state are fixed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNewComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Calls Key)
open Values (Text)
open GeneratorMeta (V num key str flag)
open FunctionNew (Form Store Reading Mode string)
variable {S : Type} {h t u : Heap S} {call : Calls S} {i j : ObjectId}
  {x y : V} {mode : Mode} {p : FunctionNew.Program}
open FunctionNew (start prepared born factory)
open FunctionNew.Run (typeName present)
open EvalBaseComposition (construct construct_iff)
open FunctionNew.Accessor (State Where Memory withBoth expect fields ready afterProbe final)
variable {hooks : Calls State} {where_ : Where}

def sentinel : Code Memory V := .read fun h =>
  fetch (DescriptorScripts.lookup h "data") fun v => .done v

def constructorCase (hooks : Calls State) : Code Memory Answers :=
  (prepare .constructor).bind fun id =>
  (read hooks id (key "prototype") 1).bind fun
  | .object proto =>
    (read hooks proto (key "constructor") 1).bind fun back =>
      (probe .constructor).bind fun d => sentinel.bind fun last =>
        fetch (typeName [1,2,3,5,7,id] back) fun tag => .done [.scalar tag,d,.scalar last]
  | _ => .blocked "missing prototype"

def prototypeCase (hooks : Calls State) (n : Nat) : Code Memory Answers :=
  (prepare .prototype).bind fun id =>
  (read hooks id (key "prototype") 1).bind fun
  | .object proto =>
    (read hooks proto (.symbol 1) 2).bind fun tag =>
      require (tag = .undef) <|
        (probe .prototype).bind fun d => sentinel.bind fun last =>
          (Flow.OrdinaryAccess.remove 1 (key "prototype")).bind fun
          | .normal true =>
            .done [.scalar (flag (decide (Objects.Value.object proto ≠ num n))),
              .scalar (str "[object Object]"),d,.scalar last]
          | _ => .blocked "cleanup failed"
  | _ => .blocked "missing prototype"

theorem constructor_eq (hooks) :
    effect (constructorCase hooks) base =
      some ([.scalar (str "function"),(FunctionNew.requested .constructor).asReading,
        .scalar (str "data")],final .constructor) := by
  obtain ⟨proto,back,_⟩ := shadow .constructor hooks
  apply trace_iff.mp
  exact bind_iff.mpr ⟨_,_,prepared_probe _,bind_iff.mpr ⟨_,_,proto,
    bind_iff.mpr ⟨_,_,back,bind_iff.mpr ⟨_,_,probed _,by rw [Trace,trace_iff];rfl⟩⟩⟩⟩

theorem prototype_eq (hooks n) :
    effect (prototypeCase hooks n) base =
      some ([.scalar (flag true),.scalar (str "[object Object]"),
        (FunctionNew.requested .prototype).asReading,.scalar (str "data")],final .prototype) := by
  obtain ⟨proto,_,tag⟩ := shadow .prototype hooks
  apply trace_iff.mp
  exact bind_iff.mpr ⟨_,_,prepared_probe _,bind_iff.mpr ⟨_,_,proto,
    bind_iff.mpr ⟨_,_,tag,Flow.VM.execution_iff.mpr (require_iff.mpr ⟨rfl,
      Flow.VM.execution_iff.mp (bind_iff.mpr ⟨_,_,probed _,by rw [Trace,trace_iff];rfl⟩)⟩)⟩⟩⟩

end JsProof.Test262.FunctionNewComposition
