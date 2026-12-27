import Test262ClassSuperRealm

/-!
The two lookups inside the child use the same home and receiver, in
source order. Getter and method callbacks require both the right
identity and the right this value. The setter first checks its argument.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassSuper
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open Objects.Compound.Property (Expression Hooks)
open SuperMethod (Scope Name)
open JsProof.Test262.Runtime (Lexeme)

def hooks (s : Site) (p : Trial) : Hooks State :=
  {plain with calls := fun fn self args h =>
    if fn == s.getter && decide (self = .object s.scope.self) && args.isEmpty then
      (.normal (num p.parentGetter),h)
    else (.throwValue .undef,h)}

def invoke (s : Site) (p : Trial) : SuperMethod.Invoke := fun h fn self => do
  guard (decide (fn = .object s.method))
  guard (decide (self = .object s.scope.self))
  return (.normal (num p.parentMethod),h)

def Member.before : Member → Bool
  | .setter n a _ => decide (num n = num a)
  | _ => true

def Member.after (v : V) : Member → Bool
  | .setter _ _ want => decide (v = num want)
  | _ => true

def getterName := Name.dot "x"
def methodName := Name.dot "method"

def Site.body (s : Site) (p : Trial) (h : World) : Option (V × World) := do
  guard p.child.before
  let (.normal a,u) ← SuperRef.evaluate (hooks s p) s.scope.home s.scope.receiver
    getterName.index h | none
  guard (decide (a = num p.expectedGetter))
  let (.normal b,t) ← SuperRef.call (hooks s p) s.scope.home s.scope.receiver
    methodName.index (invoke s p) u | none
  guard (p.child.after b)
  return (b,t)

def Body (s : Site) (p : Trial) (h : World) (v : V) (t : World) :=
  p.child.before = true ∧
  ∃ u, SuperMethod.Gets (hooks s p) s.scope getterName h (num p.expectedGetter) u ∧
    SuperMethod.Calls (hooks s p) s.scope methodName (invoke s p) u v t ∧
    p.child.after v = true

variable {s : Site} {p : Trial} {h t : World} {v : V}

theorem body_iff : s.body p h = some (v,t) ↔ Body s p h v t := by
  constructor
  · intro ok
    unfold Site.body at ok
    obtain ⟨_,pre,ok⟩ := unpack ok
    obtain ⟨⟨r,u⟩,get,ok⟩ := unpack ok
    cases r <;> try cases ok
    obtain ⟨_,seen,ok⟩ := unpack ok
    obtain ⟨⟨r,w⟩,call,ok⟩ := unpack ok
    cases r <;> try cases ok
    obtain ⟨_,post,done⟩ := unpack ok
    cases done
    rw [of_decide_eq_true (guarded seen)] at get
    exact ⟨guarded pre,u,SuperMethod.get_iff.mp get,SuperMethod.call_iff.mp call,guarded post⟩
  · rintro ⟨pre,u,get,call,post⟩
    unfold Site.body
    refine repack (by rw [pre];rfl) (repack (SuperMethod.get_iff.mpr get) ?_)
    refine repack (by rw [decide_eq_true (Eq.refl _)];rfl)
      (repack (SuperMethod.call_iff.mpr call) ?_)
    exact repack (by rw [post];rfl) rfl

theorem Body.method_result (ok : Body s p h v t) :
    v = num p.parentMethod ∧
    ∃ u, SuperMethod.Gets (hooks s p) s.scope getterName h (num p.expectedGetter) u ∧
      SuperMethod.Gets (hooks s p) s.scope methodName u (.object s.method) t := by
  obtain ⟨_,u,get,⟨fn,w,method,ok⟩,_⟩ := ok
  unfold invoke at ok
  obtain ⟨_,id,ok⟩ := unpack ok
  obtain ⟨_,_,done⟩ := unpack ok
  cases done
  rw [of_decide_eq_true (guarded id)] at method
  exact ⟨rfl,u,get,method⟩
end JsProof.Test262.ClassSuper
