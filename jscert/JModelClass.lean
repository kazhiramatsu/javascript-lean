import JModelPipeline
import Test262Class
import JOrdinary

/-! Run the existing class profile in the open state machine. The
profile's private memory, object identities and prototype links are
threaded as-is. An arbitrary extra component frames other computations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ClassProgram
open Flow Test262 Test262.Classes
variable {W Q R : Type} {sys : System (Store × W) Q R} {h t : Store}
  {w z : W} {f : Apply} {ss : List Statement}

def execute (f : Apply) (ss : List Statement) : Plan (Store × W) Q R Unit :=
  .action (fun s => (steps f s.1 ss).map fun next => ((),next,s.2)) "class statements"

theorem execute_iff :
    Runs sys (execute f ss) (h,w) () (t,z) ↔ Completes f h ss t ∧ w = z := by
  unfold execute
  rw [Runs.action_iff,← steps_iff]
  cases step : steps f h ss with
  | none =>
    constructor
    · intro bad; cases bad
    · intro bad; cases bad.1
  | some last =>
    constructor
    · intro eq; cases Option.some.inj eq; exact ⟨rfl,rfl⟩
    · rintro ⟨eq,rfl⟩; cases eq; rfl

theorem split_steps (f : Apply) (h t : Store) (prefixes suffixes : List Statement) :
    Completes f h (prefixes ++ suffixes) t ↔
      ∃ mid, Completes f h prefixes mid ∧ Completes f mid suffixes t := by
  induction prefixes generalizing h with
  | nil =>
    constructor
    · exact fun ok => ⟨_,.done,ok⟩
    · rintro ⟨_,head,tail⟩; cases head; exact tail
  | cons a as ih =>
    constructor
    · intro ok
      cases ok with
      | step observed passed more =>
        obtain ⟨mid,first,last⟩ := (ih _).mp more
        exact ⟨_,.step observed passed first,last⟩
    · rintro ⟨mid,first,last⟩
      cases first with
      | step observed passed more =>
        exact .step observed passed ((ih _).mpr ⟨_,more,last⟩)

theorem sequence (a b : List Statement) :
    Runs sys (execute f (a ++ b)) (h,w) () (t,z) ↔
      Runs sys ((execute f a).bind fun _ => execute f b) (h,w) () (t,z) := by
  rw [Runs.bind_iff,execute_iff,split_steps]
  constructor
  · rintro ⟨⟨mid,first,last⟩,rfl⟩
    exact ⟨(),(mid,w),execute_iff.mpr ⟨first,rfl⟩,execute_iff.mpr ⟨last,rfl⟩⟩
  · rintro ⟨_,⟨mid,u⟩,first,last⟩
    obtain ⟨a,h1⟩ := execute_iff.mp first
    obtain ⟨b,h2⟩ := execute_iff.mp last
    exact ⟨⟨_,a,b⟩,h1.trans h2⟩

def program (fuel : Nat) (p : Classes.Program) : Plan (Store × W) Q R Unit :=
  if p.statements.isEmpty then .blocked "empty class program" else
    .read fun s =>
      match declarations (applyCode fuel) s.1 p.classes with
      | some (.normal (),init) => .write (init,s.2) (execute (applyCode fuel) p.statements)
      | _ => .blocked "class declarations"

theorem program_iff {p : Classes.Program} {fuel : Nat} :
    Runs sys (program fuel p) (empty,w) () (t,z) ↔
      p.statements ≠ [] ∧ ∃ init,
        declarations (applyCode fuel) empty p.classes = some (.normal (),init) ∧
        Completes (applyCode fuel) init p.statements t ∧ w = z := by
  unfold program
  by_cases null : p.statements = []
  · rw [null]
    constructor
    · intro h; cases h
    · exact fun h => False.elim (h.1 rfl)
  have no : p.statements.isEmpty = false := by
    cases e : p.statements with
    | nil => exact False.elim (null e)
    | cons _ _ => rfl
  rw [no]
  change Runs sys (.read _) _ _ _ ↔ _
  rw [Runs.read_iff]
  constructor
  · intro h
    cases eq : declarations (applyCode fuel) empty p.classes with
    | none => rw [eq] at h; cases h
    | some pair =>
      obtain ⟨c,u⟩ := pair
      rw [eq] at h
      cases c with
      | typeError | throwValue => cases h
      | normal _ => exact ⟨null,u,rfl,execute_iff.mp (Runs.write_iff.mp h)⟩
  · rintro ⟨_,u,eq,done⟩
    rw [eq]
    exact .write (execute_iff.mpr done)

theorem class_pass {strict source} :
    Pass strict source ↔
      ∃ header body fuel final,
        source = script strict (header ++ body) ∧ headerGrammar header = true ∧
        Runs sys ((decode lexAll parse body).bind (program fuel)) (empty,w) () (final,w) := by
  constructor
  · rintro ⟨ts,p,⟨a,b,eq,grammar,lex⟩,read,nonempty,fuel,init,final,load,done⟩
    refine ⟨a,b,fuel,final,eq,(headerOK_eq a).symm.trans grammar,?_⟩
    exact Runs.bind_iff.mpr ⟨p,(empty,w),decode_iff.mpr ⟨ts,lex,read,rfl⟩,
      program_iff.mpr ⟨nonempty,init,load,done,rfl⟩⟩
  · rintro ⟨a,b,fuel,final,eq,grammar,run⟩
    obtain ⟨p,_,read,evaluate⟩ := Runs.bind_iff.mp run
    obtain ⟨ts,lex,parse,rfl⟩ := decode_iff.mp read
    obtain ⟨nonempty,init,load,done,_⟩ := program_iff.mp evaluate
    exact ⟨ts,p,⟨a,b,eq,(headerOK_eq a).trans grammar,lex⟩,
      parse,nonempty,fuel,init,final,load,done⟩

/-- A subsequent ordinary lookup starts at the actual post-store.
Private class entries remain in memory across the read. -/
theorem observe_after {i j k v wr e c}
    (run : Runs sys (execute f ss) (h,w) () (t,z))
    (path : Objects.Search t i k t.nodes.length (some ⟨j,.data v wr e c⟩)) :
    Completes f h ss t ∧ z = w ∧ Ordinary.JSGet t i k (.normal v,t) := by
  have proof := execute_iff.mp run
  refine ⟨proof.1,proof.2.symm,?_⟩
  let calls : Objects.Calls Memory := fun _ _ _ heap => (.typeError,heap)
  have get : Objects.Get calls t i k (.object i) t.nodes.length (.normal v,t) :=
    ⟨_,path,.data⟩
  apply Ordinary.liftGet get
  intro other lookup
  cases lookup.deterministic path
  trivial

end JsProof.JSCert.Registered.ClassProgram
