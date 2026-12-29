import Test262DocumentFormHookHost

/-!
A thrown definition sets refused and skips reflection. A successful
definition must preserve the accessor identity on the fresh descriptor
copy. The ordinary extensible case is required to take that path.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.DocumentFormHook
open Objects Values
open Objects.Properties (Field defineProperty)
open DescriptorCopies (Saved save save_iff)

def Program.k (p : Program) := Key.string p.key
def Program.field (p : Program) :=
  if p.readGetter then Field.getter.key else Field.setter.key

def complete (p : Program) : Outcome Nat V → Option Bool
  | (.typeError,_) | (.throwValue _,_) => some true
  | (.normal x,t) => do
    let a ← save t 5 p.k
    return decide (x = .object 5) &&
      decide (a.source = .accessor (some 1) none false false) &&
      decide (search a.heap a.id p.field 1 = some (some ⟨a.id,.fresh (.object 1)⟩)) &&
      decide (a.heap.extra = 0)

theorem catches (p : Program) (t : Memory) (x : V) :
    complete p (.typeError,t) = some true ∧
    complete p (.throwValue x,t) = some true := ⟨rfl,rfl⟩

def attempt (p : Program) (b : Bool) :=
  defineProperty .object (hooks p) (after b) 3 (.object 5) p.k (.object 4)

def accepted (p : Program) : Option Bool := do
  let (.normal x,t) ← attempt p true | none
  complete p (.normal x,t)

def check (p : Program) : Bool :=
  decide (accepted p = some true) &&
    (p.injected || decide (attempt p false = some (.typeError,after false)))

def Installed (p : Program) : Prop :=
  ∃ t a, attempt p true = some (.normal (.object 5),t) ∧
    Saved t 5 p.k a ∧ a.source = .accessor (some 1) none false false ∧
    Get ArraySize.inert a.heap a.id p.field (.object a.id) 1 (.normal (.object 1),a.heap) ∧
    a.heap.extra = 0

theorem installed {p} (ok : accepted p = some true) : Installed p := by
  unfold accepted at ok
  obtain ⟨⟨r,t⟩,ran,ok⟩ := Assign.bind_some_iff.mp ok
  cases r with
  | normal v =>
    change complete p (.normal v,t) = _ at ok
    rw [complete] at ok
    obtain ⟨a,copied,done⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨checks,count⟩ := Bool.and_eq_true_iff.mp (Option.some.inj done)
    obtain ⟨checks,read⟩ := Bool.and_eq_true_iff.mp checks
    obtain ⟨target,own⟩ := Bool.and_eq_true_iff.mp checks
    rw [of_decide_eq_true target] at ran
    exact ⟨t,a,ran,save_iff.mp copied,of_decide_eq_true own,
      ⟨_,search_iff.mpr (of_decide_eq_true read),.data⟩,of_decide_eq_true count⟩
  | _ => cases ok

theorem converted {p : Program} (ok : Installed p) :
    ∃ fields mid before updated,
      Objects.Properties.toDescriptor (hooks p) (after true) 3 (.object 4) =
        some (.normal fields,mid) ∧ fields.valid = true ∧ mid.node 5 = some before ∧
      Objects.Properties.Applied before p.k fields updated := by
  obtain ⟨t,_,done,_⟩ := ok
  obtain ⟨d,m,o,n,conv,good,node,applied,_⟩ :=
    Objects.Properties.successful_definition done
  exact ⟨d,m,o,n,conv,good,node,applied⟩

def run (p : Program) (host : Host) : Option Bool := do
  let some (i,h) ← guardThenCall host | return true
  complete p (← defineProperty .object (hooks p) h 3 (.object i) p.k (.object 4))

def Verified (p : Program) :=
  Installed p ∧
  (p.injected = false → attempt p false = some (.typeError,after false)) ∧
  ∀ host, (p.injected = true → host = .form true) → run p host = some true

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨success,test⟩ := Bool.and_eq_true_iff.mp ok
  have success := of_decide_eq_true success
  have no : p.injected = false → attempt p false = some (.typeError,after false) := by
    intro unbound
    rw [unbound] at test
    exact of_decide_eq_true test
  refine ⟨installed success,no,?_⟩
  intro host allowed
  unfold run
  cases host with
  | unbound => rw [skips_absent];rfl
  | noMethod => rw [skips_missing.1];rfl
  | form b =>
    rw [(creates b).1]
    change ((attempt p b).bind fun out => complete p out) = _
    cases b with
    | false =>
      cases bind : p.injected with
      | true => cases allowed bind
      | false => rw [no bind];rfl
    | true =>
      obtain ⟨t,_,result,_⟩ := installed success
      unfold accepted at success
      rw [result] at success ⊢
      exact success

end JsProof.Test262.DocumentFormHook
