import FlowBinaryStatement

/-!
Compile each mode separately, from the same source and the original
strict-sensitive parse. The VM starts with the binary profile's world.
Only the full file initializes declarations. Adjacent fragments share
both the initial declaration pass and the complete boundary world.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryComposition
open Values Objects BinaryScript
open GeneratorMeta (V key str flag num)
open Objects.Compound (Binary)
open Flow.Effect (Implements)

variable {sys : Runtime} {h t u : World} {strict : Bool} {r : Reply}
  {v x y : V} {fault : Fault} {e left right : BinaryScript.Expr}
variable {program xs ys : BinaryScript.Program}

def compile (strict : Bool) : BinaryScript.Program → Code Unit :=
  Flow.Series.compile (command strict)

def Executes (strict : Bool) (program : BinaryScript.Program) (h t : World) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (compile strict program) h)
    (Flow.VM.start (.done ()) t)

theorem sequence_iff :
    Flow.Runs sys (compile strict program) h () t ↔ BinaryScript.Runs strict program h t := by
  induction program generalizing h with
  | nil =>
    rw [compile,Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .done,fun trace => by cases trace; rfl⟩
  | cons a more ih =>
    rw [compile,Flow.Series.cons]
    constructor
    · rintro ⟨_,first,tail⟩; exact .next (command_iff.mp first) (ih.mp tail)
    · intro trace
      cases trace with
      | next head rest => exact ⟨_,command_iff.mpr head,ih.mpr rest⟩

theorem execution_iff : Executes strict program h t ↔ BinaryScript.Runs strict program h t :=
  Flow.VM.execution_iff.trans sequence_iff

theorem result_iff : Executes strict program h t ↔ run strict program h = some t :=
  execution_iff.trans BinaryScript.run_iff.symm

theorem unique (a : Executes strict program h t) (b : Executes strict program h u) : t = u :=
  (execution_iff.mp a).unique (execution_iff.mp b)

theorem append_iff : Executes strict (xs ++ ys) h t ↔
    ∃ u, Executes strict xs h u ∧ Executes strict ys u t :=
  Flow.Series.trace_append

theorem cannot_resume (failure : run strict xs h = none) : ¬ Executes strict (xs ++ ys) h t := by
  intro full
  obtain ⟨_,prefixRun,_⟩ := append_iff.mp full
  have ok := result_iff.mp prefixRun
  rw [failure] at ok
  cases ok

theorem wp_iff {post : Flow.Post World Unit} :
    Flow.wp sys (compile strict program) post h ↔
    ∃ t, Executes strict program h t ∧ post () t := by
  constructor
  · rintro ⟨⟨⟩,_,ok,valid⟩
    exact ⟨_,execution_iff.mpr (sequence_iff.mp ok),valid⟩
  · rintro ⟨_,ok,valid⟩
    exact ⟨(),_,sequence_iff.mpr (execution_iff.mp ok),valid⟩

theorem compose {pre mid : World → Prop} {post : Flow.Post World Unit}
    (first : Flow.Triple sys pre (compile strict xs) (fun _ h => mid h))
    (second : Flow.Triple sys mid (compile strict ys) post) :
    Flow.Triple sys pre (compile strict (xs ++ ys)) post := by
  intro s holds
  obtain ⟨u,head,boundary⟩ := wp_iff.mp (first s holds)
  obtain ⟨t,tail,valid⟩ := wp_iff.mp (second u boundary)
  exact wp_iff.mpr ⟨t,append_iff.mpr ⟨u,head,tail⟩,valid⟩

def scriptPlan (strict : Bool) (program : BinaryScript.Program) : Code Unit :=
  (setup program).bind fun _ => compile strict program

def File (strict : Bool) (program : BinaryScript.Program) (t : World) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (scriptPlan strict program) initial)
    (Flow.VM.start (.done ()) t)

theorem file_iff : File strict program t ↔ Executes strict program (start program) t := by
  rw [File,Flow.VM.execution_iff,scriptPlan,Flow.Runs.bind_iff,Executes,Flow.VM.execution_iff]
  constructor
  · rintro ⟨⟨⟩,_,initialized,body⟩
    cases setup_iff.mp initialized
    exact body
  · intro body
    exact ⟨(),_,setup_iff.mpr rfl,body⟩

theorem final_iff : File strict program t ↔ run strict program (start program) = some t :=
  file_iff.trans result_iff

theorem split_iff : File strict (xs ++ ys) t ↔
    ∃ u, Executes strict xs (declareAll ys (declareAll xs initial)) u ∧ Executes strict ys u t := by
  rw [file_iff,append_iff,start,setup_append]

def Accepted (strict : Bool) (p : BinaryScript.Program) : Prop :=
  p.any Statement.assertion = true ∧ ∃ t, File strict p t

theorem accepted_iff : Accepted strict program ↔
    program.any Statement.assertion = true ∧ ∃ t, BinaryScript.Runs strict program (start program) t :=
  and_congr_right fun _ => exists_congr fun _ => file_iff.trans execution_iff

theorem check_iff : check strict program = true ↔ Accepted strict program :=
  BinaryScript.check_iff.trans accepted_iff.symm

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ header body ts p, effective = script strict (header ++ body) ∧
    headerOK header = true ∧ BinaryScript.Lex.Scanned false (bytes body) ts ∧
    Parsed strict ts p ∧ Accepted strict p

theorem pass_iff {effective : String} : Pass strict effective ↔ BinaryScript.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => accepted_iff

theorem pass {p : BinaryScript.Program} {s : Bool} {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse s ts = some p)
    (ok : check s p = true) : Pass s (script s src) :=
  ⟨header,body,ts,p,congrArg (script s) bind,comment,BinaryScript.lexed lex,
    BinaryScript.parsed read,check_iff.mp ok⟩

theorem promote {src : String} (all : ∀ mode, BinaryScript.Pass mode (script mode src)) :
    ∀ mode, Pass mode (script mode src) :=
  fun mode => pass_iff.mpr (all mode)

end JsProof.Test262.BinaryComposition
