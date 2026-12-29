import Test262NewCaptureInvoke

/-!
One fresh realm provides a callable, nonconstructible parseInt. Neither failed construction enters the function. Each TypeError is allocated in the caller's realm. Reading the inherited .constructor property must yield the actual local intrinsic observed by assert.throws.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NewCapture
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object Outcome Completion)
open Objects.CallSequence (Argument Action construct Constructed collect Collected single)
open RelationOrder (Store State bind write read reference key num)
open GeneratorMeta (unpack repack ascii)
open LiteralMethod (Probe)

namespace Foreign

def remote := (RelationOrder.initial false).nodes.length
def functionBase := remote+1
def parseIntId := remote+2
def errorCtor := remote+3
def errorBase := remote+4
def global := remote+5
def realm := remote+6

def host (strict : Bool) : Store :=
  let h := RelationOrder.initial (!strict)
  {h with nodes := h.nodes ++ [
    {},
    {prototype := some remote},
    GeneratorMeta.fn functionBase "parseInt" 2,
    GeneratorMeta.fn functionBase "TypeError" 1 [GeneratorMeta.link errorBase false],
    {prototype := some remote,properties := [(key "constructor",RelationOrder.prop (.object errorCtor))]},
    {prototype := some remote,properties := [(key "parseInt",RelationOrder.prop (.object parseIntId))]},
    {properties := [(key "global",.fresh (.object global))]}]}

def callable (id : ObjectId) := id == parseIntId

def obtainFn (h : Store) : Option (ObjectId × Store) := do
  let (.normal (.object g),t) ← read h realm (key "global") | none
  let (.normal (.object f),u) ← read t g (key "parseInt") | none
  guard (callable f)
  pure (f,bind u "otherParseInt" (.object f))

def readFn (h : Store) : Option (Outcome State V) := do
  pure (.normal (← RelationOrder.lookup h "otherParseInt"),h)

theorem located (strict : Bool) :
    let h := host strict
    Objects.Get RelationOrder.dormant h realm (key "global") (.object realm) h.nodes.length
      (.normal (.object global),h) ∧
    Objects.Get RelationOrder.dormant h global (key "parseInt") (.object global) h.nodes.length
      (.normal (.object parseIntId),h) ∧
    obtainFn h = some (parseIntId,bind h "otherParseInt" (.object parseIntId)) ∧
    callable parseIntId = true ∧ enabled h parseIntId = false ∧
    h.node parseIntId = some (GeneratorMeta.fn functionBase "parseInt" 2) ∧
    functionBase ≠ 10 ∧ errorBase ≠ 16 ∧ errorCtor ≠ 7 := by
  cases strict <;> exact ⟨RelationOrder.read_iff.mp rfl,RelationOrder.read_iff.mp rfl,
    rfl,rfl,rfl,rfl,by decide,by decide,by decide⟩

def check (h : Store) (args : List (Argument State)) : Option (ObjectId × Store) := do
  let (.typeError,t) ← construct ops h readFn args | none
  let (.object err,u) ← RelationOrder.catchValue (.typeError,t) | none
  let (.normal (.object ctor),w) ← read u err (key "constructor") | none
  guard (ctor == 7)
  pure (err,w)

theorem localError {h args i t} (ok : check h args = some (i,t)) :
    ∃ u, Constructed ops h readFn args (.typeError,u) ∧
      u.node i = none ∧ (u.allocate {prototype := some 16}).1 = i ∧
      let w := (u.allocate {prototype := some 16}).2
      w.node i = some {prototype := some 16} ∧
      Objects.Get RelationOrder.dormant w i (key "constructor") (.object i) w.nodes.length
        (.normal (.object 7),t) := by
  obtain ⟨⟨ans,u⟩,ran,ok⟩ := unpack ok
  cases ans with
  | typeError =>
    obtain ⟨⟨v,w⟩,made,ok⟩ := unpack ok
    cases made
    obtain ⟨⟨result,last⟩,inherited,ok⟩ := unpack ok
    cases result with
    | normal value =>
      cases value with
      | object ctor =>
        obtain ⟨_,eq,ok⟩ := unpack ok
        cases ok
        have same := Nat.eq_of_beq_eq_true (GeneratorMeta.guarded eq)
        subst ctor
        exact ⟨u,Objects.CallSequence.construct_iff.mp ran,u.allocate_fresh {prototype := some 16},
          rfl,u.node_allocate {prototype := some 16},RelationOrder.read_iff.mp inherited⟩
      | _ => cases ok
    | _ => cases ok
  | _ => cases ok

def withArgs (n : Nat) : List (Argument State) := [single (CallInvalid.normal (num n))]

def run (strict : Bool) (n : Nat) : Option Store := do
  let (_,h) ← obtainFn (host strict)
  let (i,t) ← check h (withArgs n)
  let (j,u) ← check t []
  guard (i != j)
  pure u

theorem distinct (strict : Bool) (n : Nat) :
    let h := bind (host strict) "otherParseInt" (.object parseIntId)
    let t := (h.allocate {prototype := some 16}).2
    let u := (t.allocate {prototype := some 16}).2
    check h (withArgs n) = some (h.nodes.length,t) ∧
    check t [] = some (t.nodes.length,u) ∧ h.nodes.length ≠ t.nodes.length ∧
    run strict n = some u := by
  cases strict <;> exact ⟨rfl,rfl,by decide,rfl⟩
end Foreign

end JsProof.Test262.NewCapture
