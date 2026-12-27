import Test262ClassDefaultObserve

/-!
Every successful new carries a recursive derivation down to its base
body. A failed class call retains its input state. Source order applies
to setup, constructor effects, statements and observations alike.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassDefault
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open JsProof.Test262.Runtime (Lexeme)

def save (m : Machine) (self : ObjectId) (w : World) : Option String → Option Machine
  | none => some {m with heap := w}
  | some x => do
    m.fresh x
    return {m with heap := put w x (.object self)}

def make (m : Machine) (dest : Option String) (name : String) (args : List V) : Option Machine := do
  let cls ← m.lookup name
  let (self,w) ← cls.build m.heap args cls.id
  save m self w dest

def Makes (m : Machine) (dest : Option String) (name : String) (args : List V) (t : Machine) :=
  ∃ cls self w, m.lookup name = some cls ∧
    Creates m.heap cls args cls.id self w ∧ save m self w dest = some t

theorem makes_iff {m t : Machine} {dest : Option String} {name : String} {args : List V} :
    make m dest name args = some t ↔ Makes m dest name args t := by
  constructor
  · intro ok
    unfold make at ok
    obtain ⟨cls,found,ok⟩ := unpack ok
    obtain ⟨⟨self,w⟩,built,finished⟩ := unpack ok
    exact ⟨cls,self,w,found,creates_iff.mp built,finished⟩
  · rintro ⟨cls,self,w,found,built,finished⟩
    exact repack found (repack (creates_iff.mpr built) finished)

def Machine.reset (m : Machine) (n : Nat) : Option Machine := do
  guard (ObjectBox.lookup m.heap "calls").isSome
  return {m with heap := put m.heap "calls" (num n)}

def step (m : Machine) : Command → Option Machine
  | .define name decl => m.define name decl
  | .variable name value => m.init name value
  | .poison msg => m.poison msg
  | .reset n => m.reset n
  | .construct dest name args => make m dest name args
  | .callError name args => callError m name args
  | .observe lhs rhs => observe m lhs rhs

def Step (m : Machine) : Command → Machine → Prop
  | .define name decl,t => m.define name decl = some t
  | .variable name value,t => m.init name value = some t
  | .poison msg,t => m.poison msg = some t
  | .reset n,t => m.reset n = some t
  | .construct dest name args,t => Makes m dest name args t
  | .callError name args,t => Rejected m name args t
  | .observe lhs rhs,t => Observed m lhs rhs t

def execute (m : Machine) : List Command → Option Machine
  | [] => some m
  | c::cs => do execute (← step m c) cs

inductive Trace : Machine → List Command → Machine → Prop where
  | done : Trace m [] m
  | next : Step m c t → Trace t cs w → Trace m (c::cs) w

variable {m t u w : Machine} {c : Command} {cs front back : List Command}

theorem step_iff : step m c = some t ↔ Step m c t := by
  cases c with
  | construct => exact makes_iff
  | callError => exact rejected_iff
  | observe => exact observed_iff
  | _ => exact Iff.rfl

theorem execute_iff : execute m cs = some w ↔ Trace m cs w := by
  induction cs generalizing m with
  | nil =>
    constructor
    · intro ok;cases ok; exact .done
    · intro ok;cases ok;rfl
  | cons c cs ih =>
    rw [execute]
    constructor
    · intro ok
      obtain ⟨t,step,more⟩ := unpack ok
      exact .next (step_iff.mp step) (ih.mp more)
    · intro ok
      cases ok with
      | next step more => exact repack (step_iff.mpr step) (ih.mpr more)

theorem Trace.focus (steps : Trace m (front ++ c::back) w) :
    ∃ a b, Trace m front a ∧ Step a c b ∧ Trace b back w := by
  induction front generalizing m with
  | nil => cases steps with | next first rest => exact ⟨_,_,.done,first,rest⟩
  | cons x xs ih =>
    rw [List.cons_append] at steps
    cases steps with
    | next first rest =>
      obtain ⟨_,_,before,current,after⟩ := ih rest
      exact ⟨_,_,.next first before,current,after⟩

theorem Trace.asserted {lhs rhs : Term} (steps : Trace m (front ++ .observe lhs rhs::back) w) :
    ∃ before value, Trace m front before ∧ lhs.eval before = some value ∧
      rhs.eval before = some value ∧ Trace before back w := by
  obtain ⟨_,_,pre,⟨rfl,_,left,right⟩,post⟩ := steps.focus
  exact ⟨_,_,pre,left,right,post⟩

theorem Trace.skipped {name : String} {args : Option (List V)}
    (steps : Trace m (front ++ .callError name args::back) w) :
    ∃ before cls vs, Trace m front before ∧ before.lookup name = some cls ∧
      callArgs before cls args = some vs ∧ withoutNew before cls = some (.typeError,before.heap) ∧
      Trace before back w := by
  obtain ⟨_,_,pre,⟨_,_,found,loaded,called,rfl⟩,post⟩ := steps.focus
  exact ⟨_,_,_,pre,found,loaded,called,post⟩
end JsProof.Test262.ClassDefault
