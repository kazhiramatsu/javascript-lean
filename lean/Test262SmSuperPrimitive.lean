import Test262SmSuperPrimitiveStrict

/-!
Success is equivalent to the entire sequence of fresh constructions, lookups, explicit receiver bindings and assertion values. The heap grows by exactly one object at each check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperPrimitive
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open Objects.Iteration

def inputValue (p : Program) : Input → V
  | .number n => num n
  | .text s => .primitive (.text s)
  | .boolean b => flag b
  | .symbol => .symbol (symbol p)
  | .null => .primitive .null
  | .undef => .undef

def ok (p : Program) (q : Probe) :=
  HarnessSelf.equal (inputValue p q.recv) (inputValue p q.expected)

inductive Trace (p : Program) : Store → List Probe → Store → Prop where
  | done : Trace p h [] h
  | more : Forward h q.computed (inputValue p q.recv) →
      inputValue p q.recv = inputValue p q.expected →
      Trace p (step h) rest t → Trace p h (q::rest) t

theorem Trace.exact {p h xs t} (r : Trace p h xs t) :
    xs.all (ok p) = true ∧ t.nodes.length = h.nodes.length + xs.length := by
  induction r with
  | done => exact ⟨rfl,rfl⟩
  | @more h rest t q f a tail ih =>
    refine ⟨?_,?_⟩
    · rw [List.all_cons,Bool.and_eq_true]
      exact ⟨(HarnessSelf.same_iff _ _).mpr a,ih.1⟩
    · rw [ih.2]
      change (h.nodes ++ [receiver 14]).length + rest.length = _
      rw [List.length_append,List.length_singleton,List.length_cons,Nat.add_assoc,
        Nat.add_comm 1 rest.length]

theorem trace {p h xs} (s : Stable p h) (yes : xs.all (ok p) = true) :
    ∃ t, Trace p h xs t ∧ Stable p t := by
  induction xs generalizing h with
  | nil => exact ⟨h,.done,s⟩
  | cons q rest ih =>
    rw [List.all_cons,Bool.and_eq_true] at yes
    obtain ⟨t,run,u⟩ := ih s.keep yes.2
    exact ⟨t,.more (s.forward _ _) ((HarnessSelf.same_iff _ _).mp yes.1) run,u⟩

def approved (p : Program) := p.checks.all (ok p)
def Runs (p : Program) :=
  Built p ∧ ∃ t, Trace p (ready p) p.checks t ∧ Stable p t ∧
    t.nodes.length = 18 + p.checks.length

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro yes
    obtain ⟨t,run,s⟩ := trace (stable p) (xs:=p.checks) yes
    exact ⟨built p,t,run,s,run.exact.2⟩
  · rintro ⟨_,_,run,_,_⟩
    exact run.exact.1

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmSuperPrimitive
