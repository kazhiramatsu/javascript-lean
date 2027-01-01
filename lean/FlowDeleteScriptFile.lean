import FlowDeleteWrites

/-!
A stack request executes one statement. A store, a failed lookup and every
subsequent check see exactly the same world as in the source semantics.
Static legality applies to the full file before evaluation begins.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.DeleteComposition.Script
open DeleteScript
open ObjectBox (World)
open Flow.ObjectEffect (require require_iff prepare prepare_iff)

def statement (strict : Bool) : Statement → Code Unit
  | .declare _ none | .function _ => .done ()
  | .declare x (some e) => write strict (.binding x) e
  | .callback => prepare (fun h => install strict h "foo")
  | .set target e => write strict target e
  | .discard e => (result strict e).bind fun _ => .done ()
  | .expect e cmp expected _ =>
    (result strict e).bind fun got => require (cmp.accepts got expected)
  | .caught x v => caught strict x v

variable {sys : System} {strict : Bool} {h t u : World} {s : Statement}
  {ss xs ys : List Statement} {p : DeleteScript.Program}

theorem statement_iff : Flow.Runs sys (statement strict s) h () t ↔ Step strict h t s := by
  cases s with
  | function =>
    rw [statement,Flow.Runs.done_iff,Step]
    exact ⟨fun ok => ok.2.symm,fun ok => ⟨rfl,ok.symm⟩⟩
  | declare x init =>
    cases init with
    | none =>
      rw [statement,Flow.Runs.done_iff,Step]
      exact ⟨fun ok => ok.2.symm,fun ok => ⟨rfl,ok.symm⟩⟩
    | some => rw [statement,Step]; exact written_iff
  | callback => exact prepare_iff
  | set => exact written_iff
  | discard =>
    rw [statement,Flow.Runs.bind_iff,Step]
    constructor
    · rintro ⟨v,_,ran,done⟩; cases done; exact ⟨v,(result_exact _ _).mp ran⟩
    · rintro ⟨v,ran⟩; exact ⟨v,_,(result_exact _ _).mpr ran,.done⟩
  | expect =>
    rw [statement,Flow.Runs.bind_iff,Step]
    constructor
    · rintro ⟨v,_,ran,seen⟩
      obtain ⟨ok,rfl⟩ := require_iff.mp seen
      exact ⟨v,(result_exact _ _).mp ran,ok⟩
    · rintro ⟨v,ran,ok⟩
      exact ⟨v,t,(result_exact _ _).mpr ran,require_iff.mpr ⟨ok,rfl⟩⟩
  | caught => exact caught_iff

def compile : List Statement → Code Unit
  | [] => .done ()
  | s::ss => .request s fun _ => compile ss

def Evaluates (strict : Bool) (h : World) (ss : List Statement) (t : World) : Prop :=
  Flow.VM.Trace (statement strict) (Flow.VM.start (compile ss) h) (Flow.VM.start (.done ()) t)

theorem evaluates_iff : Evaluates strict h ss t ↔ Steps strict h ss t := by
  rw [Evaluates,Flow.VM.execution_iff]
  induction ss generalizing h with
  | nil =>
    rw [compile]
    exact ⟨fun ok => (by cases ok; exact .done),fun ok => by cases ok; exact .done⟩
  | cons s tail ih =>
    rw [compile,Flow.Runs.request_iff]
    constructor
    · rintro ⟨_,⟨⟩,_,head,rest⟩
      exact .next (statement_iff.mp head) (ih.mp rest)
    · intro ok
      cases ok with
      | next head rest => exact ⟨trivial,(),_,statement_iff.mpr head,ih.mpr rest⟩

theorem execute_iff : Evaluates strict h ss t ↔ steps strict h ss = some t :=
  evaluates_iff.trans steps_iff.symm

theorem unique (a : Evaluates strict h ss t) (b : Evaluates strict h ss u) : t = u :=
  Option.some.inj ((execute_iff.mp a).symm.trans (execute_iff.mp b))

theorem append_iff : Evaluates strict h (xs ++ ys) t ↔
    ∃ u, Evaluates strict h xs u ∧ Evaluates strict u ys t := by
  induction xs generalizing h with
  | nil =>
    constructor
    · intro run; exact ⟨_,evaluates_iff.mpr .done,run⟩
    · rintro ⟨_,done,rest⟩; cases evaluates_iff.mp done; exact rest
  | cons s ss ih =>
    rw [List.cons_append]
    constructor
    · intro ran
      cases evaluates_iff.mp ran with
      | next head rest =>
        obtain ⟨_,first,last⟩ := ih.mp (evaluates_iff.mpr rest)
        exact ⟨_,evaluates_iff.mpr (.next head (evaluates_iff.mp first)),last⟩
    · rintro ⟨_,first,last⟩
      cases evaluates_iff.mp first with
      | next head tail =>
        have rest := ih.mpr ⟨_,evaluates_iff.mpr tail,last⟩
        exact evaluates_iff.mpr (.next head (evaluates_iff.mp rest))

def Accepted (strict : Bool) (p : DeleteScript.Program) (t : World) : Prop :=
  ∃ h, Prepared strict p h ∧ Evaluates strict h p.code t

theorem accepted_iff : Accepted strict p t ↔ Passed strict p t := by
  constructor
  · rintro ⟨_,setup,ran⟩; exact ⟨_,setup,evaluates_iff.mp ran⟩
  · rintro ⟨_,setup,ran⟩; exact ⟨_,setup,evaluates_iff.mpr ran⟩

theorem legal (ok : Accepted strict p t) : p.code.all (Statement.legal strict) = true :=
  (accepted_iff.mp ok).legal

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts program h, LexedWith DeleteScript.lexAll strict src ts ∧
    DeleteScript.parse ts = some program ∧ Accepted strict program h

theorem pass_iff {src} : Pass strict src ↔ DeleteScript.Pass strict src := by
  constructor
  · rintro ⟨_,_,_,lex,parsed,ok⟩; exact ⟨_,_,_,lex,parsed,accepted_iff.mp ok⟩
  · rintro ⟨_,_,_,lex,parsed,ok⟩; exact ⟨_,_,_,lex,parsed,accepted_iff.mpr ok⟩

end JsProof.Test262.DeleteComposition.Script
