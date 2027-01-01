import FlowTemporalBuiltinSequence

/-!
Lift the four VM observations to the same realm-independent condition
and source contract as TemporalBuiltin. Internal slots and symbol
counters are arbitrary, and are preserved in addition to the heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBuiltinComposition
open Objects Objects.Temporal TemporalBuiltin
open GeneratorMeta (V key flag)
open IntrinsicOwn (Reads)
open TemporalWorld
open Flow (Runs)

variable {S : Type} {sys : Machine S} {w t : World S} {h : Heap S} {strict b : Bool}
  {global o : Object} {root i j : ObjectId} {calls : IntrinsicType.Callability}
  {ids : Parents} {p : TemporalBuiltin.Program} {q : Query} {v : V}

theorem accepts {f : Properties.Method → Bool} {m : Properties.Method} {xs : Properties.Table}
    (mem : m ∈ xs) (ok : f m = true) : xs.any f = true := by
  induction mem with
  | head => rw [List.any_cons,ok,Bool.true_or]
  | tail _ _ ih => rw [List.any_cons,ih,Bool.or_true]

theorem allowed {target : Target} (listed : target.Listed) : target.admitted = true := by
  cases target with
  | now => rfl
  | ctor | instanceProto =>
    obtain ⟨m,mem,name⟩ := listed
    exact accepts mem (decide_eq_true name)
  | method =>
    obtain ⟨m,mem,owner,name⟩ := listed
    exact accepts mem ((Bool.and_eq_true _ _).mpr ⟨decide_eq_true owner,decide_eq_true name⟩)

theorem matched : check p = true ↔ Matches p := by
  refine ⟨matches_check,?_⟩
  rintro ⟨target,ext,tag,parent,query⟩
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨⟨⟨allowed target,ext⟩,(Properties.same_iff _ _).mpr tag⟩,decide_eq_true parent⟩,query⟩

def shell (h : Heap S) : World S := ⟨h,fun _ => none,0⟩

def File (strict : Bool) (p : TemporalBuiltin.Program) : Prop :=
  Matches p ∧ ∀ (S : Type) (global : Object) (w : World S) calls ids root i,
    Live w.heap calls ids root i p.target →
      Trace (compile strict global calls ids root i p) w () w

theorem file_iff : File strict p ↔ Verified strict p := by
  constructor
  · rintro ⟨match_,run⟩
    exact ⟨match_,fun S h calls ids root i live =>
      (executes_iff.mp (run S {} (shell h) calls ids root i live)).1⟩
  · rintro ⟨match_,observed⟩
    exact ⟨match_,fun S _ w calls ids root i live =>
      executes_iff.mpr ⟨observed S w.heap calls ids root i live,rfl⟩⟩

theorem check_iff : check p = true ↔ File strict p :=
  ⟨fun ok => file_iff.mpr (verified ok strict),fun ok => matched.mpr ok.1⟩

theorem realized (ok : File strict p) (global : Object) :
    Trace (compile strict global (Example.calls p.target) Example.parents 4 0 p)
      (shell (Example.heap p.target)) () (shell (Example.heap p.target)) :=
  ok.2 Unit global _ _ _ _ _ (Example.live _)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File strict p

theorem pass_iff {effective : String} : Pass strict effective ↔ TemporalBuiltin.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem pass {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,check_iff.mp ok⟩

end JsProof.Test262.TemporalBuiltinComposition
