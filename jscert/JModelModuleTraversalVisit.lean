import JModelModuleRead
import FlowLinear
import Test262ModuleTraversalRun

/-!
Read every dependency with its actual filename, in source list order.
Run DFS on an explicit task list. Entering a new module schedules its
children before the remaining work. Visits to known names can be
skipped without allocating a second position on the stack.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TraversalVisit
open Test262 Test262.ModuleTraversal
open Flow.Linear (machine)
open Modules (File)

variable {W Q R B : Type} {sys : Flow.System W Q R} {s : W}
  {reader : Runtime.Tokens → Option B}
  {db : Code} {p q : Plan} {ks : List Task}

inductive Bodies (sys : Flow.System W Q R) (s : W) (reader : Runtime.Tokens → Option B) :
    List File → List (String × B) → Prop where
  | nil : Bodies sys s reader [] []
  | cons : ModuleRead.Read sys reader f s b s → Bodies sys s reader fs bs →
      Bodies sys s reader (f::fs) ((f.name,b)::bs)

def Sources {A P : Type} (sys : Flow.System W Q R) (s : W)
    (first : Runtime.Tokens → Option A) (reader : Runtime.Tokens → Option B)
    (make : String → A → List (String × B) → P) (files : List File) (p : P) :=
  ∃ f fs a bs, files = f :: fs ∧ ModuleRead.Read sys first f s a s ∧
    Bodies sys s reader fs bs ∧ p = make f.name a bs

theorem ordered {fs bs} (h : Bodies sys s reader fs bs) :
    bs.map Prod.fst = fs.map File.name := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg (List.cons _) ih

def perform (db : Code) (k : Task) : Flow.Linear.Code Plan (List Task) :=
  .action (fun p => (step db p k).map Prod.swap) "invalid module dependency step"

def walk (db : Code) : Nat → List Task → Flow.Linear.Code Plan Unit
  | 0,_ => .blocked "incomplete module traversal"
  | _ + 1,[] => .done ()
  | n + 1,k :: ks => (perform db k).bind fun more => walk db n (more ++ ks)

theorem perform_iff {k more} :
    Flow.Runs machine (perform db k) p more q ↔ step db p k = some (q,more) := by
  rw [perform,Flow.Runs.action_iff]
  cases step db p k with
  | none => simp
  | some r =>
    obtain ⟨a,b⟩ := r
    simp [and_comm]

theorem already_seen {x} (known : p.known x = true) :
    Flow.Runs machine (perform db (.visit x)) p [] p :=
  perform_iff.mpr (revisit known)

theorem finite {n} :
    Flow.Runs machine (walk db n ks) p () q ↔ visit db n p ks = some q := by
  induction n generalizing ks p with
  | zero =>
    constructor
    · rw [walk]; intro h; cases h
    · rw [visit]; intro h; cases h
  | succ n ih =>
    cases ks with
    | nil => simp [walk,visit,Flow.Runs.done_iff]
    | cons k ks =>
      rw [walk,Flow.Runs.bind_iff,visit]
      constructor
      · rintro ⟨more,u,run,tail⟩
        rw [perform_iff.mp run]
        exact ih.mp tail
      · intro h
        obtain ⟨⟨u,more⟩,run,tail⟩ := Objects.Assign.bind_some_iff.mp h
        exact ⟨more,u,perform_iff.mpr run,ih.mpr tail⟩

def Walk (db : Code) (p : Plan) (ks : List Task) (q : Plan) :=
  ∃ n, Flow.Runs machine (walk db n ks) p () q

theorem walk_iff : Walk db p ks q ↔ Visits db p ks q := by
  constructor
  · rintro ⟨_,h⟩; exact visited (finite.mp h)
  · intro h
    induction h with
    | nil => exact ⟨1,.done⟩
    | next head _ ih =>
      obtain ⟨n,run⟩ := ih
      exact ⟨n+1,Flow.Runs.bind_iff.mpr ⟨_,_,perform_iff.mpr head,run⟩⟩

end JsProof.JSCert.Registered.TraversalVisit
