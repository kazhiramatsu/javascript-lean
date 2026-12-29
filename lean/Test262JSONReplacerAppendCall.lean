import Test262JSONInterceptor
import Test262Methods
import ObjectStringExotic
import Test262JSONForwardWrite

/-! For closed data returned by toJSON, the replacer either concatenates
two strings or tests a named text property and appends in place.
Fresh boxed strings are observed only by missing, non-index keys. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONReplacerAppend
open Objects
open Values (Text)
open GeneratorMeta (V ascii)
open JSONMethodState (State)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)

def absent (name : String) (xs : Text) : Bool :=
  xs.length ≤ Arrays.maxLength &&
  (StringIndex.property xs (.string (ascii name))).isNone &&
  !JSONStringRealm.inherited (ascii name) &&
  !["length","substr","trimLeft","trimRight","anchor","big","blink","bold","fixed",
    "fontcolor","fontsize","italics","link","small","strike","sub","sup"].contains name &&
  !(Properties.standard "String").any (fun ⟨owner,k,_,_⟩ =>
    owner == ["String","prototype"] && k == name)

def combine (x y : Text) : Option Text := do
  guard (x.length + y.length ≤ 9007199254740991)
  return x ++ y

def read (s : State) (i : ObjectId) (k : Key) : Option Text := do
  let o ← s.node i
  let some (.data _ _ _ _) := o.own k | none
  let (.normal (.primitive (.text x)),_) ← Objects.get JSONReviver.noGetters s i k (.object i)
    s.nodes.length | none
  return x

def update (s : State) (i : ObjectId) (k : Key) (suffix : Text) : Option State := do
  let o ← s.node i
  guard (decide (o.prototype = some 0))
  let x ← read s i k
  if x.isEmpty then return s
  let y ← read s i k
  let z ← combine y suffix
  JSONForwardWrite.store s i k (.primitive (.text z))

def body (name : Option String) (suffix : Text) : JSONInterceptor.Body :=
  fun s _holder _key value => do
    match name,value with
    | none,.primitive (.text x) =>
      return (.normal (.primitive (.text (← combine x suffix))),s)
    | some k,.primitive (.text x) =>
      guard (x.isEmpty || absent k x)
      return (.normal value,s)
    | some k,.object i =>
      let t ← update s i (.string (ascii k)) suffix
      return (.normal value,t)
    | _,_ => none

theorem updated {s i k suffix t} (ok : update s i k suffix = some t) :
    ∃ x, read s i k = some x ∧
      ((x.isEmpty = true ∧ t = s) ∨
        (x.isEmpty = false ∧ combine x suffix = some (x ++ suffix) ∧
          Set JSONReviver.noGetters s i k (.primitive (.text (x ++ suffix)))
            (.object i) s.nodes.length (.normal true,t))) := by
  unfold update at ok
  obtain ⟨o,got,rest⟩ := bind_some_iff.mp ok
  obtain ⟨_,allowed,rest⟩ := bind_some_iff.mp rest
  obtain ⟨x,lookup,rest⟩ := bind_some_iff.mp rest
  refine ⟨x,lookup,?_⟩
  cases hx : x.isEmpty with
  | true =>
    rw [ite_eq_left hx] at rest
    exact .inl ⟨rfl,(Option.some.inj rest).symm⟩
  | false =>
    rw [hx] at rest
    obtain ⟨y,again,rest⟩ := bind_some_iff.mp rest
    rw [lookup] at again
    cases again
    obtain ⟨z,joined,stored⟩ := bind_some_iff.mp rest
    have hz : x ++ suffix = z := by
      unfold combine at joined
      obtain ⟨_,_,last⟩ := bind_some_iff.mp joined
      exact Option.some.inj last
    subst z
    exact .inr ⟨rfl,joined,JSONForwardWrite.ordinary got
      (of_decide_eq_true (acceptedGuard allowed)) stored⟩

end JsProof.Test262.JSONReplacerAppend
