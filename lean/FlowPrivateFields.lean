import FlowPrivateAccess
import FlowHeritageRules

/-! InitializeInstanceElements and static initialization share the same
ordering. All private methods and paired accessors are installed before
any initializer. A failed stamp retains the completed prefix. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow
open Objects (Object)

namespace Brand

variable {sys : Machine} {s u t : World} {o : Object} {id i : Nat}
  {x : String} {v old : Slot} {rest : List (String × Slot)} {r : Exit Unit}

theorem install_next (live : s.heap.node i = some o)
    (absent : find s.heap ⟨i,id,x⟩ = none) :
    Runs sys (installAll id i ((x,v) :: rest)) s r t ↔
      Runs sys (installAll id i rest) {s with heap := put s.heap ⟨i,id,x⟩ v} r t := by
  rw [installAll]
  exact Runs.after_value (k := fun _ => installAll id i rest)
    ((insert_iff live absent).mpr ⟨rfl,rfl⟩)

theorem install_stops (live : s.heap.node i = some o)
    (present : find s.heap ⟨i,id,x⟩ = some old) :
    Runs sys (installAll id i ((x,v) :: rest)) s r t ↔ .error .typeError = r ∧ s = t := by
  rw [installAll]
  exact Runs.after_error (k := fun _ => installAll id i rest)
    ((duplicate_iff live present).mpr ⟨rfl,rfl⟩)

theorem methods_persist {a : Address} (found : find s.heap a = some old)
    (ran : Runs sys (installAll id i rest) s r t) : find t.heap a = some old := by
  induction rest generalizing s with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp ran
    exact found
  | cons p rest ih =>
    obtain ⟨name,slot⟩ := p
    cases live : s.heap.node i with
    | none =>
      rw [installAll,Act.bind,Runs.bind_iff] at ran
      obtain ⟨_,_,step,_⟩ := ran
      rw [install,inspect,Runs.read_iff] at step
      change Runs _ (match s.heap.node i with
        | none => Plan.blocked _
        | some _ => _) _ _ _ at step
      rw [live] at step
      cases step
    | some obj =>
      cases seen : find s.heap ⟨i,id,name⟩ with
      | some w =>
        obtain ⟨rfl,rfl⟩ := (install_stops live seen).mp ran
        exact found
      | none =>
        have ne : a ≠ ⟨i,id,name⟩ := by
          intro eq
          rw [eq,seen] at found
          cases found
        apply ih _ ((install_next live seen).mp ran)
        exact (find_other ne _ slot).trans found

end Brand

namespace Heritage

variable {sys : Machine} {m : Module} {s t u : World} {o : Object} {id i : Nat}
  {name : String} {e : Expr} {v : Val} {out : Reply} {err : Abrupt}
  {rest : List (ClassKey × Expr)} {old : Brand.Slot} {data : ClassData}
  {fn : Closure} {side : Bool} {cs : Contracts}

theorem private_field (value : Runs sys (eval m e) s (.ok v) u)
    (live : u.heap.node i = some o) (absent : Brand.find u.heap ⟨i,id,name⟩ = none) :
    Runs sys (addFields m id i ((.hidden name,e) :: rest)) s out t ↔
      Runs sys (addFields m id i rest)
        {u with heap := Brand.put u.heap ⟨i,id,name⟩ (.field v)} out t := by
  rw [addFields]
  apply Runs.after_value (v := ())
  rw [addField,Runs.after_value value]
  exact (Brand.insert_iff live absent).mpr ⟨rfl,rfl⟩

theorem duplicate_field (value : Runs sys (eval m e) s (.ok v) u)
    (live : u.heap.node i = some o) (present : Brand.find u.heap ⟨i,id,name⟩ = some old) :
    Runs sys (addFields m id i ((.hidden name,e) :: rest)) s out t ↔
      .error .typeError = out ∧ u = t := by
  rw [addFields]
  apply Runs.after_error
  rw [addField,Runs.after_value value]
  exact (Brand.duplicate_iff live present).mpr ⟨rfl,rfl⟩

theorem failed_initializer (bad : Runs sys (eval m e) s (.error err) u) :
    Runs sys (addFields m id i ((.hidden name,e) :: rest)) s out t ↔
      .error err = out ∧ u = t := by
  rw [addFields]
  apply Runs.after_error
  rw [addField]
  exact bad.aborted

theorem static_block {body : List Stmt}
    (done : Runs sys (exec m (.block body)) s (.ok ()) u) :
    Runs sys (addFields m id id ((.block,.staticBlock body) :: rest)) s out t ↔
      Runs sys (addFields m id id rest) u out t := by
  rw [addFields]
  exact Runs.after_value (k := fun _ => addFields m id id rest) done

def initStart (fn : Closure) (home i : Nat) (s : World) : World :=
  ⟨s.heap,Env.methodFrame home :: fn.frames,.object i⟩

theorem fields_iff (found : closureAt s.heap id = some fn)
    (cls : fn.classData = some data) :
    Runs (guarded m cs) (.send (.fields id i side)) s out t ↔
      ∃ u, Runs (guarded m cs) (Act.bind
        (Brand.installAll id i (if side then data.staticMethods else data.methods)) fun _ =>
        addFields m id i (if side then data.statics else data.fields))
        (initStart fn (if side then id else data.prototype) i s) out u ∧
        t = {s with heap := u.heap} := by
  rw [Runs.send_iff,and_iff_right (show (guarded m cs).permit (.fields id i side) s from trivial)]
  change Runs _ (fields m id i side) _ _ _ ↔ _
  rw [fields,Runs.read_iff,found]
  dsimp only
  rw [cls]
  exact executeIn_iff

end Heritage
end JsProof.Flow
