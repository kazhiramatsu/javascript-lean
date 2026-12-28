import Test262ReferenceCounterSetup

/-!
A call uses the same function object at both sites and retains the bound receiver and the discarded postfix value in its execution trace. Each step exposes the complete resulting heap for the next read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceCounter
open Values (Text)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key)
open WithEval (globalScope)
open ReferenceDelete (context global start put read cell own state ordinary constant)
open AnnexProperty (allowed permit)
open Objects
open ReferenceFields (World get write hooks)

open ReferenceUpdate (lexical op)
open Compound.ArithmeticNumber (sum)
open FunctionReturn (enter Frame)
open ArrayCallback (bindThis BindsThis bindThis_iff)

def invoke (s : Site) (f : Closure) (second : Bool) (h : World) :
    Option (V × V × World) := do
  let (method,raw,h) ← target f.strict s second h
  guard (method = .object f.id)
  guard (h.node f.id = some f.object)
  let (receiver,h) ← bindThis rejectBox 0 f.strict h raw
  let (old,t) ← increment f.strict f.captured h
  pure (receiver,old,t)

def Invoked (s : Site) (f : Closure) (second : Bool) (h : World) (receiver old : V) (t : World) :=
  ∃ raw w a, Target f.strict s second h (.object f.id) raw w ∧
    w.node f.id = some f.object ∧ BindsThis rejectBox 0 w f.strict raw receiver a ∧
    Objects.Update.Executes (lexical f.strict f.captured) (op .after) a (.normal old,t)

theorem invoke_iff {s f second h receiver old t} :
    invoke s f second h = some (receiver,old,t) ↔ Invoked s f second h receiver old t := by
  constructor
  · intro ok
    obtain ⟨⟨method,raw,w⟩,dest,ok⟩ := unpack ok
    obtain ⟨_,same,ok⟩ := unpack ok
    obtain ⟨_,node,ok⟩ := unpack ok
    obtain ⟨⟨x,u⟩,bound,ok⟩ := unpack ok
    obtain ⟨⟨y,v⟩,inc,ok⟩ := unpack ok
    cases ok
    rw [guard] at same node
    split at same
    · rename_i found
      subst method
      split at node
      · exact ⟨raw,w,u,target_iff.mp dest,by assumption,bindThis_iff.mp bound,increment_iff.mp inc⟩
      · cases node
    · cases same
  · rintro ⟨raw,w,u,dest,node,bound,inc⟩
    unfold invoke
    refine repack (target_iff.mpr dest) ?_
    have live : guard (w.node f.id = some f.object) = some () := by
      rw [guard,ite_eq_left node]
      rfl
    exact repack (show guard ((.object f.id : V) = .object f.id) = some () by
      rw [guard,ite_eq_left rfl]; rfl) (repack live (repack (bindThis_iff.mpr bound)
        (repack (increment_iff.mpr inc) rfl)))

def closure (strict : Bool) (s : Site) : Closure :=
  ⟨if s.owner.isSome then 6 else 5,s.inferred,s.counter,strict⟩

def snapshot (strict : Bool) (s : Site) (n : Nat) : World :=
  let f := closure strict s
  let fields := (global.put (key s.counter) (cell (num n))).put
    (key s.method) (cell (.object f.id) (s = .assigned))
  let h :=
    match s.owner with
    | none => state fields
    | some x =>
      let g := (global.put (key x) (cell (.object 4))).put (key s.counter) (.fresh (num n))
      ((state g).allocate (ordinary.put (key s.method) (.fresh (.object f.id)))).2
  (create strict s h).2

def self (strict : Bool) (s : Site) (second : Bool) : V :=
  if s.owner.isSome then .object 4 else if second || !strict then .object 0 else .undef

theorem initialized (strict s) :
    prepare strict s = some (closure strict s,snapshot strict s 0) := by
  cases strict <;> cases s <;> rfl

theorem observed (strict s n) :
    read (Site.counter s) strict (snapshot strict s n) = some (num n,snapshot strict s n) := by
  cases strict <;> cases s <;> rfl

theorem calls (strict s) :
    let f := closure strict s
    Invoked s f false (snapshot strict s 0) (self strict s false) (num 0) (snapshot strict s 1) ∧
    Invoked s f true (snapshot strict s 1) (self strict s true) (num 1) (snapshot strict s 2) := by
  cases strict <;> cases s <;> exact ⟨invoke_iff.mp rfl,invoke_iff.mp rfl⟩

theorem deterministic {s f second h r v t q u w}
    (a : Invoked s f second h r v t) (b : Invoked s f second h q u w) :
    r = q ∧ v = u ∧ t = w := by
  have eq := Option.some.inj ((invoke_iff.mpr a).symm.trans (invoke_iff.mpr b))
  cases eq
  exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.ReferenceCounter
