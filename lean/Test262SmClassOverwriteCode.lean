import Test262SmClassOverwriteClass

/-!
A checked counter is the global result binding. Reject arithmetic outside the exact binary64 range, invalid receiver paths and unresolved calls. The dynamic Function captures the global environment. Construction has no counter effect until the returned callable is invoked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassOverwrite
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SmSuperSpread (cls)

open SmSuperDispatch (number)

open Objects.Iteration
open SmClassMembers (Entry Constructor Definition Body Defined define define_iff dataFn dataFn_iff held same endCheck)
open SmClassMembers (Closure)


open Objects.Properties (validate)
open ClassStatic.Kind (request)
theorem replaces (extensible : Bool) (g s : Option Nat) (f : Nat) :
    validate extensible (some (.accessor g s false true)) (request f .method) =
      some (ClassDefinition.method f) := rfl

theorem switches (extensible : Bool) (f g : Nat) :
    validate extensible (some (ClassDefinition.method f)) (request g .getter) =
      some (.accessor (some g) none false true) := rfl

theorem merges (extensible : Bool) (g s : Nat) :
    validate extensible (some (.accessor (some g) none false true)) (request s .setter) =
      some (.accessor (some g) (some s) false true) ∧
    validate extensible (some (.accessor none (some s) false true)) (request g .getter) =
      some (.accessor (some g) (some s) false true) := ⟨rfl,rfl⟩

def add (h : World) (n : Nat) : World :=
  let y := h.extra.result+n
  {h with extra := {h.extra with result:=y, valid:=h.extra.valid && decide (y ≤ 2^53)}}

def reset (h : World) (n : Nat) : World :=
  {h with extra := {h.extra with result:=n, valid:=h.extra.valid && decide (n ≤ 2^53)}}

theorem exact_add {h n} (ok : (add h n).extra.valid = true) :
    h.extra.valid = true ∧
    (Values.Number.ofNat h.extra.result).finiteUnits = some (false,h.extra.result * 2^1074) ∧
    (Values.Number.ofNat n).finiteUnits = some (false,n * 2^1074) ∧
    (Values.Number.ofNat (add h n).extra.result).finiteUnits =
      some (false,h.extra.result * 2^1074 + n * 2^1074) := by
  obtain ⟨valid,small⟩ := Bool.and_eq_true _ _ |>.mp ok
  have bounded : h.extra.result+n ≤ 2^53 := of_decide_eq_true small
  refine ⟨valid,Values.Number.natural_exact (Nat.le_trans (Nat.le_add_right _ _) bounded),
    Values.Number.natural_exact (Nat.le_trans (Nat.le_add_left _ _) bounded),?_⟩
  change (Values.Number.ofNat (h.extra.result+n)).finiteUnits = _
  rw [Values.Number.natural_exact bounded,Nat.add_mul]

def failed (h : World) : Outcome Memory V :=
  (.normal .undef,{h with extra := {h.extra with valid:=false}})

def eval (h : World) : Effect → Outcome Memory V
  | .empty => (.normal .undef,h)
  | .bump n => (.normal .undef,add h n)
  | .raise s => (.throwValue (.primitive (.text s)),h)
  | .factory s n =>
    if compile s = some n then
      let a := FunctionNew.ordinary h "anonymous" 0
      (.normal (.object a.1),register a.2 a.1 none (.bump n))
    else failed h

def call : Calls Memory := fun f recv args h =>
  match recv,args,find h f with
  | .object _,[],some slot => eval h slot.code
  | _,_,_ => failed h

theorem called {h f x code} (hit : find h f = some code) :
    call f (.object x) [] h = eval h code.code := by
  unfold call
  rw [hit]

theorem compiled {s n} (h : World) (source : Dynamic s n) :
    let a := FunctionNew.ordinary h "anonymous" 0
    let t := register a.2 a.1 none (.bump n)
    eval h (.factory s n) = (.normal (.object a.1),t) ∧
    h.node a.1 = none ∧ t.node a.1 = some (FunctionNew.ordinaryFunction "anonymous" 0 h.nodes.length) ∧
    t.extra.result = h.extra.result ∧
    ∀ x, call a.1 (.object x) [] t = (.normal .undef,add t n) := by
  have pair := FunctionNew.pair h "anonymous" 0
  refine ⟨?_,pair.2.2.1,pair.2.2.2.2.1,rfl,?_⟩
  · rw [eval,ite_eq_left (compile_iff.mpr source)]
  · intro x
    exact called (registered _ _ _ _)

theorem raises {h f i key s} (hit : find h f = some ⟨f,key,.raise s⟩) :
    call f (.object i) [] h = (.throwValue (.primitive (.text s)),h) :=
  called hit

end JsProof.Test262.SmClassOverwrite
