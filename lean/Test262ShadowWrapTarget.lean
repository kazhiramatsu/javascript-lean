import Test262ShadowWrapCopy
import ObjectDelete

/-!
The inner function is a fresh declaration or named arrow. Only its
name and length can be reached and the ordinary descriptor updates
run before allocation of an outer wrapper. Getter calls record the
exact receiver and arguments even on exceptional completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowWrap
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ShadowBase (V num str)
open Objects.BoundProperties (info lengthKey nameKey)
open Objects.BoundMetadata (SetInfo setInfo lengthValue)

inductive Field where
  | length | name
  deriving Repr, DecidableEq, Lean.ToExpr

def Field.key : Field → Key
  | .length => lengthKey
  | .name => nameKey

inductive Material where
  | null | undef | zero | bigint | flag | nan | infinity | symbol | array | object
  deriving Repr, DecidableEq, Lean.ToExpr

def Material.spell : Material → Text
  | .null => ascii "null"
  | .undef => ascii "undefined"
  | .zero => ascii "0"
  | .bigint => ascii "1n"
  | .flag => ascii "false"
  | .nan => ascii "NaN"
  | .infinity => ascii "Infinity"
  | .symbol => ascii "Symbol()"
  | .array => ascii "[]"
  | .object => ascii "{}"

def Material.realize : Material → V
  | .null => .primitive .null
  | .undef => .undef
  | .zero => num 0
  | .bigint => .primitive (.big 1)
  | .flag => .primitive (.flag false)
  | .nan => .primitive (.number .nan)
  | .infinity => .primitive (.number .posInfinity)
  | .symbol => .symbol 4
  | .array | .object => .object 5

def materials : List Material := [.null,.undef,.zero,.bigint,.flag,.nan,.infinity,.symbol,.array,.object]

theorem not_text (m : Material) (s : Text) : m.realize ≠ .primitive (.text s) := by
  cases m <;> intro bad <;> cases bad

theorem no_conversion (m : Material) : title m.realize = str "" := unnamed (not_text m)

inductive Edit where
  | plain (pair : Bool)
  | deleteLength
  | getter (field : Field) (value : Option V)
  | rename (value : Material)
  deriving Repr, Lean.ToExpr

structure Event where
  fn : ObjectId
  receiver : V
  args : List V
  deriving Repr, DecidableEq

abbrev Store := Heap (List Event)
def target := 3
def getter := 4
def proto := 2

def initial (arity : Nat) : Store :=
  ⟨[{}, {prototype := some 0}, {}, ShadowBase.fn "fn" arity,
     ShadowBase.fn "" 0, {prototype := some 0}],[]⟩

def getterDesc : Objects.Properties.Fields :=
  {getter := some (some getter), enumerable := some false, configurable := some true}
def dataDesc (m : Material) : Objects.Properties.Fields :=
  {value := some m.realize, enumerable := some false, configurable := some true}

def alter (k : Key) (d : Objects.Properties.Fields) :=
  let outcome := Objects.Properties.applyOne .object (initial 0) target k d
  match outcome with
  | some (.normal (.object i),t) => if i = target then some t else none
  | _ => none

def build : Edit → Option Store
  | .plain pair => some (initial (if pair then 2 else 0))
  | .deleteLength => do
    let (.normal true,t) ← Deletion.remove (initial 0) target lengthKey | none
    return t
  | .getter k _ => alter k.key getterDesc
  | .rename m => alter nameKey (dataDesc m)

def Built : Edit → Store → Prop
  | .plain pair,h => h = initial (if pair then 2 else 0)
  | .deleteLength,h => Deletion.Removed (initial 0) target lengthKey (.normal true,h)
  | .getter k _,h =>
    Objects.Properties.Applies .object (initial 0) target k.key getterDesc (.normal (.object target),h)
  | .rename m,h =>
    Objects.Properties.Applies .object (initial 0) target nameKey (dataDesc m) (.normal (.object target),h)

theorem alter_iff :
    alter k d = some h ↔ Objects.Properties.Applies .object (initial 0) target k d
      (.normal (.object target),h) := by
  rw [← Objects.Properties.applyOne_iff,alter]
  dsimp only
  constructor
  · intro ok
    split at ok
    · rename_i i t step
      split at ok
      · rename_i hit
        subst i
        cases ok
        exact step
      · cases ok
    · cases ok
  · intro run;rw [run];rfl

theorem build_iff : build edit = some h ↔ Built edit h := by
  cases edit with
  | plain => exact ⟨fun eq => (Option.some.inj eq).symm,fun eq => congrArg some eq.symm⟩
  | getter | rename => rw [build,Built,alter_iff]
  | deleteLength =>
    rw [build,Built,← Deletion.remove_iff]
    constructor
    · intro ok
      obtain ⟨⟨c,u⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
      cases c with
      | typeError | throwValue => cases rest
      | normal b =>
        cases b with
        | false => cases rest
        | true => cases rest;exact hit
    · intro ok;rw [ok];rfl

def read (edit : Edit) : Calls (List Event) := fun fn self args h =>
  let t := {h with extra := ⟨fn,self,args⟩::h.extra}
  match edit with
  | .getter _ (some x) => (.normal x,t)
  | .getter _ none =>
    let (e,s) := t.allocate {prototype := some 0}
    (.throwValue (.object e),s)
  | _ => (.typeError,t)

def execute (e : Edit) := (build e).bind (wrap Proxies.inert (read e) proto target)

def Executed (e : Edit) (out : Outcome (List Event) ObjectId) :=
  ∃ h raw, Built e h ∧ Copied Proxies.inert (read e) proto target h raw ∧ boundary raw = out

theorem execute_iff : execute e = some out ↔ Executed e out := by
  rw [execute,Assign.bind_some_iff,Executed]
  constructor
  · rintro ⟨h,hit,ok⟩
    obtain ⟨u,p,k⟩ := wrap_iff.mp ok
    exact ⟨h,u,build_iff.mp hit,p,k⟩
  · rintro ⟨h,u,p,k,z⟩
    exact ⟨h,build_iff.mpr p,wrap_iff.mpr ⟨u,k,z⟩⟩

end JsProof.Test262.ShadowWrap
