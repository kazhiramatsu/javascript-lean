import Test262ComputedCoerceConvert

/-!
Every computed element contributes one method call before descriptor installation. The key heap and the declaration heap are disjoint because the callbacks access only the primitive counter and the two private logs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedCoerce
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open Classes.WithComputed (Prim)
open ComputedOrder (Site Frame ValueDef Probe)
open ComputedAccess (fold Steps fold_iff)
open JsProof.Test262.Runtime (Tokens Lexeme)

open Classes.WithComputed (keyOf)
open Objects.Assign (bind_some_iff)

theorem converted_once {keys h second k t}
    (ok : evaluate keys h (.computed second) = some (k,t)) :
    ∃ e, Objects.Conversion.Exotic.FromObject ops 0 h (keys.id second) (some .string)
        (.normal (.primitive e.returned.datum),t) ∧
      keyOf e.returned = some k ∧ e.receiver = keys.id second ∧
      e.before = h.extra.count ∧ t.extra.history = e::h.extra.history ∧
      t.extra.count = h.extra.count+1 := by
  rw [evaluate] at ok
  obtain ⟨⟨status,after⟩,ran,ok⟩ := bind_some_iff.mp ok
  cases status with
  | normal v =>
    obtain ⟨e,logged,ok⟩ := bind_some_iff.mp ok
    obtain ⟨name,convertedKey,ok⟩ := bind_some_iff.mp ok
    cases ok
    rw [record] at logged
    cases hist : t.extra.history with
    | nil => rw [hist] at logged; cases logged
    | cons newest previous =>
      simp only [hist] at logged
      split at logged
      · rename_i yes
        obtain ⟨receiver,before,rfl,rfl,count⟩ := yes
        cases logged
        exact ⟨_,exotic ran,convertedKey,receiver,before,rfl,count⟩
      · cases logged
  | _ => cases ok

structure StatePair where
  hooks : Store
  object : Classes.Store
  deriving Repr

def step (keys : Keys) (f : Frame) (s : StatePair) (e : Entry) : Option StatePair := do
  let (k,t) ← evaluate keys s.hooks e.name
  let heap ← f.install s.object k e.value
  pure ⟨t,heap⟩

def Step (keys : Keys) (f : Frame) (s : StatePair) (e : Entry) (after : StatePair) :=
  ∃ k, evaluate keys s.hooks e.name = some (k,after.hooks) ∧
    f.install s.object k e.value = some after.object

theorem step_iff {keys f s e after} :
    step keys f s e = some after ↔ Step keys f s e after := by
  constructor
  · intro ok
    rw [step] at ok
    obtain ⟨⟨k,t⟩,key,ok⟩ := bind_some_iff.mp ok
    obtain ⟨heap,installed,ok⟩ := bind_some_iff.mp ok
    cases ok
    exact ⟨k,key,installed⟩
  · rintro ⟨k,key,installed⟩
    simp only [step,key,Option.bind_eq_bind,Option.bind_some,installed]
    rfl

def count : List Entry → Nat
  | [] => 0
  | ⟨.plain _,_⟩::tail => count tail
  | ⟨.computed _,_⟩::tail => count tail + 1

theorem exactly_once {keys f s es after} (run : Steps (Step keys f) s es after) :
    after.hooks.extra.count = s.hooks.extra.count + count es := by
  induction run with
  | done => rfl
  | @next s e t es finish event _ ih =>
    obtain ⟨k,key,_⟩ := event
    cases e with
    | mk name value =>
      cases name with
      | plain units =>
        change evaluate keys s.hooks (.plain units) = _ at key
        rw [evaluate] at key
        obtain ⟨_,_,key⟩ := bind_some_iff.mp key
        have eq : s.hooks = t.hooks := congrArg Prod.snd (Option.some.inj key)
        rw [ih,eq,count]
      | computed second =>
        obtain ⟨_,_,_,_,_,_,inc⟩ := converted_once (second := second) key
        rw [ih,inc,count,Nat.succ_add,Nat.add_succ]

end JsProof.Test262.ComputedCoerce
