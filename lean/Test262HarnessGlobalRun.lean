import Test262HarnessGlobalLookup

/-!
Each unsuccessful lookup constructs a new Test262Error. The second lookup runs on the already updated heap, and the global var binding survives both catches.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessGlobal
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

inductive Initializer : String → V → Prop where
  | binding (read : fetch false "Array" base = some x) : Initializer "return Array" x
  | bare : Initializer "return " .undef

theorem evaluated (other : String → V) :
    Initializer ("return " ++ "Array") (generated other Query.array.name) ∧
    Initializer ("return " ++ "") (generated other Query.hidden.name) :=
  ⟨.binding helper_inputs.2.1,.bare⟩

def present (q : Query) : Bool :=
  match answer q with
  | .found x => Identity.same x ctor
  | _ => false

def reason (q : Query) : Option Text :=
  match answer q with
  | .found _ => none
  | .inaccessible => some (ascii "this implementation could not obtain " ++ ascii q.name)
  | .unknown => some (ascii "unknown well-known intrinsic " ++ ascii q.name)

def declared := after "intrinsicArray" ctor base

def allocated (h : World) (msg : Text) :=
  h.allocate {prototype := some 3,properties := [TryCatch.field "message" (.primitive (.text msg))]}

def catcher := TryCatch.catchAs "thrown" (HarnessSelf.catches false (.object 2) [])

def Rejected (q : Query) (h t : World) :=
  ∃ msg e, reason q = some msg ∧
    HarnessSelf.failWith msg h = some (.thrown e,t) ∧
    property t e "constructor" = some (.object 2) ∧
    property t e "message" = some (.primitive (.text msg)) ∧
    TryFlow.Execution .undef (HarnessSelf.failWith msg) (some catcher) none h (.returned .undef,t)

theorem two_rejections (x y : Query) (mx my : Text)
    (left : reason x = some mx) (right : reason y = some my) :
    ∃ h t, Rejected x declared h ∧ Rejected y h t ∧
      h.nodes.length = declared.nodes.length+1 ∧ t.nodes.length = h.nodes.length+1 ∧
      fetch false "intrinsicArray" t = some ctor := by
  let m := allocated declared mx
  let n := allocated m.2 my
  have a : HarnessSelf.failWith mx declared = some (.thrown (.object m.1),m.2) := rfl
  have b : HarnessSelf.failWith my m.2 = some (.thrown (.object n.1),n.2) := rfl
  have a' : catcher (.object m.1) m.2 = some (.returned .undef,m.2) := rfl
  have b' : catcher (.object n.1) n.2 = some (.returned .undef,n.2) := rfl
  exact ⟨m.2,n.2,⟨mx,_,left,a,rfl,rfl,TryFlow.caught a a'⟩,
    ⟨my,_,right,b,rfl,rfl,TryFlow.caught b b'⟩,rfl,rfl,rfl⟩

def ReadArray (q : Query) (strict : Bool) :=
  ∃ v, answer q = .found v ∧
    HarnessSelf.declare strict "intrinsicArray" v base = some declared ∧
    fetch strict "intrinsicArray" declared = some v ∧
    fetch strict "Array" declared = some ctor ∧
    Identity.same v ctor = true

theorem present_iff : present q = true ↔ ∀ strict, ReadArray q strict := by
  constructor
  · intro yes strict
    cases q with
    | array => refine ⟨ctor,rfl,?_,?_,?_,rfl⟩ <;> cases strict <;> rfl
    | _ => cases yes
  · intro ok
    obtain ⟨v,found,_,_,_,equal⟩ := ok false
    rw [present,found]
    exact equal

def TableRun (a b c : Query) :=
  (∀ (other : String → V) (q : Query), lookup (generated other) q.name names = answer q) ∧
  (∀ strict, ReadArray a strict) ∧
  ∃ h t, Rejected b declared h ∧ Rejected c h t ∧
    h.nodes.length = declared.nodes.length+1 ∧ t.nodes.length = h.nodes.length+1 ∧
    fetch false "intrinsicArray" t = some ctor

theorem exists_reason : (reason x).isSome = true ↔ ∃ msg, reason x = some msg := by
  cases reason x with
  | none =>
    constructor
    · intro bad;cases bad
    · rintro ⟨_,bad⟩;cases bad
  | some m => exact ⟨fun _ => ⟨m,rfl⟩,fun _ => rfl⟩

theorem table_iff : (present a && (reason b).isSome && (reason c).isSome) = true ↔
    TableRun a b c := by
  rw [Bool.and_eq_true,Bool.and_eq_true,present_iff,exists_reason,exists_reason]
  constructor
  · rintro ⟨⟨arr,mx,left⟩,my,right⟩
    exact ⟨projected,arr,two_rejections b c mx my left right⟩
  · rintro ⟨_,arr,h,t,⟨mx,_,left,_⟩,⟨my,_,right,_⟩,_⟩
    exact ⟨⟨arr,mx,left⟩,my,right⟩

theorem errors_differ : reason .hidden ≠ reason .absent := by
  intro bad; cases bad

end JsProof.Test262.HarnessGlobal
