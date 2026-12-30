import ObjectRegExpEvalLine

/-! ECMA-262 (2025) §§12.3 and 12.9.5. Distinguish EOF immediately
after an unpaired backslash from a comment, a line terminator, or
an ordinary unclosed token. Reuse the same four-state scanner. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpTrailing
open Values (Text)
open RegExpLine (Mode Terminator advance Walk End scan scalar Rejected)

def trailing : Mode → Text → Option Bool
  | .escaped b,[] => some b
  | _,[] => none
  | m,c::cs =>
    if Terminator c then none else
    match advance m c with
    | .more q => trailing q cs
    | _ => none

inductive Pending : Mode → Text → Bool → Prop where
  | eof : Pending (.escaped b) [] b
  | more : ¬Terminator c → advance m c = .more q → Pending q cs b → Pending m (c::cs) b

theorem Pending.run (ok : Pending m s b) : trailing m s = some b := by
  induction ok with
  | eof => rfl
  | more clean step _ ih => rw [trailing,ite_eq_right clean,step];exact ih

theorem trailing_iff : trailing m s = some b ↔ Pending m s b := by
  refine ⟨fun run => ?_,Pending.run⟩
  induction s generalizing m with
  | nil =>
    cases m <;> cases run
    exact .eof
  | cons c cs ih =>
    rw [trailing] at run
    split at run
    next => cases run
    next clean =>
      cases step : advance m c <;> rw [step] at run
      case comment => cases run
      case close => cases run
      case more => exact .more clean step (ih run)

theorem Pending.walk (ok : Pending m s b) : Walk m s .other := by
  induction ok with
  | eof => exact .empty
  | more clean step _ ih => exact .step clean step ih

theorem Pending.unclosed (ok : Pending m s b) (tail : Text) :
    ¬Walk m s (.slash tail) := by
  intro closed
  cases ok.walk.unique.symm.trans closed.unique

theorem Pending.no_line (ok : Pending m s b) (q : Mode) (c : Nat) :
    ¬Walk m s (.line q c) := by
  intro line
  cases ok.walk.unique.symm.trans line.unique

inductive Failure where
  | line (state : Mode) (code : Nat)
  | dangling (bracket : Bool)

def diagnose (s : Text) : Option Failure := do
  let 47::cs := s | none
  if cs.all scalar then
    match scan .first cs with
    | .line m c => some (.line m c)
    | .other => return .dangling (← trailing .first cs)
    | .slash _ => none
  else none

def Bad (s : Text) : Failure → Prop
  | .line m c => Rejected s m c
  | .dangling b => ∃ cs, s = 47::cs ∧ cs.all scalar = true ∧ Pending .first cs b ∧
      ∀ tail, ¬Walk .first cs (.slash tail)

theorem diagnosed (ok : diagnose s = some e) : Bad s e := by
  unfold diagnose at ok
  split at ok
  next cs =>
    split at ok
    next valid =>
      cases run : scan .first cs <;> rw [run] at ok
      case other =>
        obtain ⟨b,hit,eq⟩ := Assign.bind_some_iff.mp ok
        cases eq
        have pending := trailing_iff.mp hit
        exact ⟨cs,rfl,valid,pending,pending.unclosed⟩
      case line =>
        cases ok
        have path := RegExpLine.scan_iff.mp run
        exact ⟨cs,rfl,valid,path,path.terminator,path.unclosed⟩
      case slash => cases ok
    next => cases ok
  next => cases ok

theorem diagnose_iff : diagnose s = some e ↔ Bad s e := by
  refine ⟨diagnosed,fun reason => ?_⟩
  cases e with
  | line m c =>
    obtain ⟨cs,rfl,valid,trace,_⟩ := reason
    rw [diagnose,ite_eq_left valid,trace.unique]
  | dangling b =>
    obtain ⟨cs,rfl,valid,trace,_⟩ := reason
    rw [diagnose,ite_eq_left valid,trace.walk.unique]
    change (trailing Mode.first cs >>= fun k => some (Failure.dangling k)) = _
    rw [trace.run];rfl

end JsProof.Objects.RegExpTrailing
