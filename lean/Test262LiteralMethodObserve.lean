import Test262LiteralMethodPromise

/-!
A probe compares primitive values by SameValue, identifies object references directly, and recognizes a TypeError only when [[Construct]] is missing. Reading a setter and invoking it on the original receiver realizes the ordinary [[Set]] rule. Declarations preserve the optional Script completion slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralMethod
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open GeneratorMeta (num str key ascii fn)
open GeneratorMeta (unpack repack)
open Objects (Search search search_iff)

inductive Probe where
  | same (a b : V)
  | truth (b : Bool)
  | throws (out : Objects.Completion V)

def Probe.Holds : Probe → Prop
  | .same a b => a = b
  | .truth b => b = true
  | .throws out => out = .typeError

def Probe.test : Probe → Bool
  | .same (.primitive x) (.primitive y) => Harness.same x y
  | .same a b => decide (a = b)
  | .truth b => b
  | .throws out => decide (out = .typeError)

theorem Probe.test_iff (p : Probe) : p.test = true ↔ p.Holds := by
  cases p with
  | truth => exact Iff.rfl
  | throws => exact decide_eq_true_iff
  | same a b =>
    cases a <;> cases b <;> first | exact decide_eq_true_iff |
      simp only [test,Holds,Harness.same_iff,Objects.Value.primitive.injEq]

def matchesAll : List Probe → Bool
  | [] => true
  | p::ps => p.test && matchesAll ps

theorem every {xs} : matchesAll xs = true ↔ ∀ p ∈ xs, Probe.Holds p := by
  induction xs with
  | nil => exact ⟨fun _ _ h => (nomatch h),fun _ => rfl⟩
  | cons x xs ih =>
    rw [matchesAll,Bool.and_eq_true,Probe.test_iff,ih]
    constructor
    · rintro ⟨head,tail⟩ p h
      cases h with
      | head => exact head
      | tail _ m => exact tail _ m
    · intro h
      exact ⟨h _ (.head _),fun q m => h q (.tail _ m)⟩

structure Result where
  heap : Store
  slot : Option V
  probes : List Probe

def result (h : Store) (checks : List Probe) : Result := ⟨h,some .undef,checks⟩

def Result.completion (r : Result) (strict : Bool) :=
  StaticArrow.finishScript (StaticArrow.appendValue (StaticArrow.directive strict) (.normal r.slot))

theorem untouched (h : Store) (strict : Bool) :
    Result.completion ⟨h,none,[]⟩ strict = .normal (StaticArrow.expected strict) := by
  cases strict <;> rfl

theorem checked (h : Store) (checks : List Probe) (strict : Bool) :
    (result h checks).completion strict = .normal .undef := rfl

def once (h : Store) (home : ObjectId) (k : Kind) (name : String) (strict : Bool)
    (arity : Nat) (body : Body) : Option (ObjectId × Store) := do
  let (id,t) ← add h (ascii name) ⟨home,k,strict,arity,body⟩
  let f ← refer t home (ascii name) k
  guard (id == f)
  pure (f,t)

theorem installed {h home k name strict n body f t}
    (ok : once h home k name strict n body = some (f,t)) :
    retrieve f t.extra.methods = some ⟨home,k,strict,n,body⟩ ∧
    refer t home (ascii name) k = some f ∧ t.extra.names = h.extra.names ∧
    t.extra.events = h.extra.events := by
  obtain ⟨⟨i,s⟩,made,ok⟩ := unpack ok
  obtain ⟨g,found,ok⟩ := unpack ok
  obtain ⟨_,same,ok⟩ := unpack ok
  cases ok
  have eq := Nat.eq_of_beq_eq_true (GeneratorMeta.guarded same)
  subst i
  have facts := added made
  exact ⟨facts.1,found,facts.2.1,facts.2.2.1⟩

def setter (h : Store) (home : ObjectId) : Option Store := do
  let .some hit ← search h home (key "accessor") (h.nodes.length+1) | none
  let .accessor _ (some f) .. := hit.descriptor | none
  let (_,t) ← call h f (.explicit home) [.undef] false
  pure t

theorem setter_effect {h home t} (ok : setter h home = some t) :
    ∃ hit getter f e c v, Search h home (key "accessor") (h.nodes.length+1) (some hit) ∧
      hit.descriptor = .accessor getter (some f) e c ∧
      call h f (.explicit home) [.undef] false = some (v,t) ∧
      ∀ hooks : Objects.Calls Memory, hooks f (.object home) [.undef] h = (.normal v,t) →
      Objects.Set hooks h home (key "accessor") .undef (.object home)
        (h.nodes.length+1) (.normal true,t) := by
  obtain ⟨hit,found,ok⟩ := unpack ok
  cases hit with
  | none => cases ok
  | some hit =>
    change (match hit.descriptor with
      | .accessor _ (some _) .. => _
      | _ => none) = _ at ok
    split at ok
    next g f e c desc =>
      obtain ⟨⟨v,s⟩,called,ok⟩ := unpack ok
      cases ok
      refine ⟨hit,g,f,e,c,v,search_iff.mpr found,desc,called,?_⟩
      intro hooks agreement
      apply Objects.set_iff.mpr
      rw [Objects.set,found,Option.bind_some,Option.map_some,desc,Objects.writeDescriptor,agreement]
      rfl
    next => cases ok

end JsProof.Test262.LiteralMethod
