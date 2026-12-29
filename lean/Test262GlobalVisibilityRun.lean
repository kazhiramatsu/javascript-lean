import Test262GlobalVisibilityStart

/-!
Closed execution over a fresh projection is inhabited for every accepted probe sequence. Additional ordinary host properties and prototypes are allowed by complete_ordinary. A strict direct-eval loop updates its private cell without touching the heap nodes. An ordinary global loop visits its own variable exactly once.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalVisibility
open JsProof.Values JsProof.Objects
open JsProof.Objects.ForIn

open Constants (Addresses Site Identity)

variable {p : Program} {ids : Addresses} {strict : Bool} {fn : ObjectId}
  {h t : Store} {tests : List Text}

theorem in_host (p : Program) (ids : Addresses) (fn : ObjectId) (mem : k ∈ p.tests)
    (site : identify k = some s) : installed ids (p.host ids fn) k s :=
  entered _ (identified site).2.1 (table_contains _ (.tail _ mem) site) _

theorem initial (p : Program) (strict : Bool) (ids : Addresses) (fn : ObjectId)
    (known : Known p.tests) : Installed ids (p.begin strict ids fn) 0 p.tests := by
  intro k mem
  obtain ⟨s,site⟩ := known _ mem
  have atHost := in_host p ids fn mem site
  have ne : Key.string k ≠ varKey "x" := fun eq => (identified site).2.1.2.2.2 (Key.string.inj eq)
  let obj := if p.loop then (p.binding strict).declare (p.host ids fn) else p.host ids fn
  refine ⟨s,obj,site,rfl,?_⟩
  unfold obj Program.binding
  split
  · split
    · exact atHost
    · exact (Object.own_put_other _ ne _).trans atHost
  · exact atHost

theorem bound (yes : p.loop = true) (strict : Bool) (ids : Addresses) (fn : ObjectId) :
    (p.binding strict).Bound 0 (p.begin strict ids fn) := by
  unfold Program.begin Program.binding
  rw [yes]
  dsimp only
  split
  · exact True.intro
  · exact ⟨_,_,rfl,Object.own_put _ _ _⟩

theorem ends (p : Program) (strict : Bool) (ids : Addresses) (fn : ObjectId) :
    ∃ n, Ends (p.begin strict ids fn) (start 0) n := by
  let obj := if p.loop then (p.binding strict).declare (p.host ids fn) else p.host ids fn
  have node : (p.begin strict ids fn).node 0 = some obj := rfl
  have empty : obj.prototype = none := by
    unfold obj
    cases p.binding strict <;> split <;> exact (host_plain _ _ _).1
  have parent : From (p.begin strict ids fn) obj.prototype 1 := by
    rw [empty]
    exact fun _ _ enough => stop rfl enough
  exact ⟨_,from_node node parent [] _ (Nat.le_refl _)⟩

theorem local_unchanged (seq : Sequence (Binding.declarative.Passed i tests) h ks t) :
    t.nodes = h.nodes := by
  induction seq with
  | nil => rfl
  | cons first _ ih =>
    have eq := first.1
    cases eq
    exact ih

def Program.After (p : Program) (strict : Bool) (ids : Addresses) (fn : ObjectId)
    (ks : List Text) (t : Store) : Prop :=
  match p.binding strict with
  | .property slot _ => slot ∈ ks
  | .declarative => t.nodes = (p.begin strict ids fn).nodes

theorem after (ok : (p.binding strict).Bound 0 (p.begin strict ids fn))
    (run : Loop (p.binding strict) 0 p.tests (p.begin strict ids fn) ks t) :
    p.After strict ids fn ks t := by
  unfold Program.After
  cases tag : p.binding strict with
  | declarative => rw [tag] at run;exact local_unchanged run.2.2.2.1
  | property x cfg => rw [tag] at run ok;exact run.iterated ok

inductive Checks (ids : Addresses) (h : Store) : List Text → Prop where
  | done : Checks ids h []
  | more : Readable ids h 0 k → Checks ids h ks → Checks ids h (k::ks)

theorem Installed.checked (ok : Installed ids h 0 tests) : Checks ids h tests := by
  induction tests with
  | nil => exact .done
  | cons k ks ih => exact .more (ok.read (.head _)) (ih (fun a mem => ok a (.tail _ mem)))

inductive Executes (p : Program) (strict : Bool) (ids : Addresses) (fn : ObjectId) :
    Outcome (Option Text) Objects.Value → Prop where
  | probes : p.loop = false → Checks ids (p.begin strict ids fn) p.tests →
      Executes p strict ids fn (.normal .undef,p.begin strict ids fn)
  | enumerate {ks last} : p.loop = true →
      Loop (p.binding strict) 0 p.tests (p.begin strict ids fn) ks last →
      p.After strict ids fn ks last → Executes p strict ids fn (.normal .undef,last)

def Program.supported (p : Program) : Bool :=
  !p.tests.isEmpty && match p.frame with
  | .called => !p.loop
  | _ => true

def approved (dynamic : Bool) (p : Program) : Bool :=
  decide (p.frame.dynamic = dynamic) && p.supported && valid p.tests

structure Runs (dynamic strict : Bool) (p : Program) : Prop where
  dynamicCode : p.frame.dynamic = dynamic
  supported : p.supported = true
  known : Known p.tests
  execution : ∀ ids fn, Setup p.frame strict ids (p.realm ids) fn ∧
    Installed ids (p.begin strict ids fn) 0 p.tests ∧
    ∃ t, Executes p strict ids fn (.normal .undef,t)

theorem approved_iff : approved dynamic p = true ↔ Runs dynamic strict p := by
  rw [approved,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,valid_iff]
  constructor
  · rintro ⟨⟨code,surface⟩,known⟩
    refine ⟨code,surface,known,?_⟩
    intro ids fn
    have installed := initial p strict ids fn known
    refine ⟨ordinary_start p strict ids fn,installed,?_⟩
    cases loop : p.loop with
    | false => exact ⟨_,.probes loop installed.checked⟩
    | true =>
      obtain ⟨_,stop⟩ := ends p strict ids fn
      have init := bound loop strict ids fn
      obtain ⟨ks,t,walk⟩ := completed stop init installed.hidden
      exact ⟨t,.enumerate loop walk (after init walk)⟩
  · intro run
    exact ⟨⟨run.dynamicCode,run.supported⟩,run.known⟩

end JsProof.Test262.GlobalVisibility
