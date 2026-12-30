import Test262SmClassEvalEntry

/-!
Nonempty class scripts, from authenticated source to the ordered evaluation of all entries. Class code inside either Script mode is strict.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassEval
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready next)
open TryCatch (World)
open Classes.Derived (State Env install intrinsic functionPrototype objectPrototype)


def scriptRun (s : Global) : Program → Option Global
  | [] => some s
  | e::p => do scriptRun (← step s e) p

inductive Steps : Global → Program → Global → Prop where
  | done : Steps s [] s
  | one : Step s e t → Steps t p u → Steps s (e::p) u

theorem scriptRun_iff {s p t} (r : Ready s.errors) :
    scriptRun s p = some t ↔ Steps s p t := by
  induction p generalizing s with
  | nil =>
    exact ⟨fun eq => by cases eq;exact .done,fun seq => by cases seq;rfl⟩
  | cons e p ih =>
    constructor
    · intro ok
      obtain ⟨_,a,b⟩ := unpack ok
      have one := (step_iff r).mp a
      exact .one one ((ih (one.ready r)).mp b)
    · intro ok
      cases ok with
      | one a b => exact repack ((step_iff r).mpr a) ((ih (a.ready r)).mpr b)

def errors : Program → Nat
  | [] => 0
  | .success _::p => errors p
  | .unbound _ _::p => errors p + 1

theorem Steps.count {s p t} (ok : Steps s p t) :
    t.errors.nodes.length = s.errors.nodes.length + errors p := by
  induction ok with
  | done => rfl
  | one first _ ih =>
    rw [ih]
    cases first with
    | normal seq read _ =>
      simp only [conclude,seq.preserved,errors];rfl
    | reference _ _ _ checked =>
      rw [checked.effects.1]
      simp only [errors,Nat.add_assoc,Nat.add_comm 1]

def approved : Program → Bool
  | [] => false
  | e::p => (scriptRun start (e::p)).isSome

def Runs (p : Program) := p ≠ [] ∧ ∃ t, Steps start p t

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  cases p with
  | nil => exact ⟨(fun h => nomatch h),fun h => False.elim (h.1 rfl)⟩
  | cons e p =>
    rw [approved]
    constructor
    · intro ok
      cases run : scriptRun start (e::p) with
      | none => rw [run] at ok;cases ok
      | some t => exact ⟨(fun h => nomatch h),⟨t,(scriptRun_iff SmIntrinsicError.initial).mp run⟩⟩
    · rintro ⟨_,_,ok⟩
      rw [(scriptRun_iff SmIntrinsicError.initial).mpr ok];rfl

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

end JsProof.Test262.SmClassEval
