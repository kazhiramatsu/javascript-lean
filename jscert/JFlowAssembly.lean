import JFlowLinkCalls

/-!
A proof table is indexed by the exact module. Each new procedure can
use only previously proved targets. Repeated passes handle forward
references without repeatedly expanding the same shared helper.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Assembly
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Frames Integers CallArguments LinkCalls

variable {m ds : Module} {n : Nat} {cs : Contracts} {fn : Flow.Decl} {i : Nat}

def insert (depth : Nat) (table : Table m) (i : Nat) : Table m :=
  match LinkCalls.lookup i table with
  | some _ => table
  | none =>
    match found : Module.functionAt m i with
    | none => table
    | some fn =>
      match procedure depth table fn with
      | none => table
      | some p => ⟨i,fn,found,p⟩ :: table

def discover (depth : Nat) : Nat → Table m → Table m
  | 0, table => table
  | n+1, table =>
    let next := (List.range m.length).foldl (fun t j => insert depth t (j+1)) table
    if next.length = table.length ∨ next.length = m.length then next
    else discover depth n next

inductive Collection (m : Module) : Module → Type where
  | nil : Collection m []
  | cons {d : Flow.Decl} {tail : Module} :
      Procedure m d → Collection m tail → Collection m (d :: tail)

/-- The final pass binds each function body to its own source order.
A missing declaration, including an unused helper, fails the entire pass. -/
def collect (depth : Nat) (table : Table m) : (ds : Module) → Option (Collection m ds)
  | [] => some .nil
  | d :: rest => do return .cons (← procedure depth table d) (← collect depth table rest)

def compile (depth : Nat) (m : Module) : Option (Collection m m) :=
  collect depth (discover depth m.length []) m

def contract (p : Procedure m fn) : Flow.Contract where
  name := fn.name
  pre := fun _ _ args => ∃ f more, args = Arguments.pack fn.params f ++ more
  post := fun heap _ args out last => last = heap ∧
    ∀ f more, args = Arguments.pack fn.params f ++ more → out = Exponent.result (p.code.compute f)

def specs : {ds : Module} → Collection m ds → Contracts
  | _, .nil => []
  | _, .cons p rest => contract p :: specs rest

theorem destination (all : Collection m ds) (whereAt : Module.entryAt ds i = some fn) :
    ∃ p : Procedure m fn, Module.entryAt (specs all) i = some (contract p) := by
  induction all generalizing i with
  | nil => cases whereAt
  | cons first _ rest =>
    cases i with
    | zero => cases whereAt; exact ⟨first,rfl⟩
    | succ => exact rest whereAt

theorem permitted (all : Collection m m) : Permitted m (specs all) := by
  intro address d found s input more
  cases address with
  | zero => cases found
  | succ j =>
    obtain ⟨p,hit⟩ := destination (i := j) all found
    exact (permit_iff (c := contract p) found hit rfl).mpr ⟨input,more,rfl⟩

theorem satisfies (p : Procedure m fn) (gate : Permitted m cs) :
    Satisfies m cs fn (contract p) := by
  refine ⟨rfl,?_,?_⟩
  · let zero : InputsByName := fun _ => 0
    refine Contract.witness (args := Arguments.pack fn.params zero) (Arguments.valid _) ?_
    exact ⟨zero,[],(List.append_nil _).symm⟩
  · rintro heap r _ ⟨input,more,rfl⟩
    obtain ⟨t,ran,same⟩ := p.runs gate heap r input more
    refine ⟨_,_,ran,same,?_⟩
    intro other rest equal
    obtain ⟨_,also,_⟩ := p.runs gate heap r other rest
    rw [← equal] at also
    exact (ran.deterministic also).1

theorem checks (all : Collection m ds) (gate : Permitted m cs) :
    Checks m cs ds (specs all) := by
  induction all with
  | nil => exact .nil
  | cons p _ ih => exact .cons (satisfies p gate) ih

theorem verified (all : Collection m m) (nonempty : m ≠ [])
    (distinct : (m.map Flow.Decl.name).Nodup) :
    Verified m (specs all) := ⟨nonempty,distinct,checks all (permitted all)⟩

theorem checked {src : String} (parsed : Flow.parse src = .ok m) (all : Collection m m)
    (nonempty : m ≠ []) (distinct : (m.map Flow.Decl.name).Nodup) :
    ModuleResult src m (specs all) :=
  (verified all nonempty distinct).result parsed

def accepts (n : Nat) (m : Module) : Bool :=
  (!m.isEmpty && decide (m.map Flow.Decl.name).Nodup) && (compile n m).isSome

theorem present (ok : accepts n m = true) : m ≠ [] := by
  intro eq
  subst m
  cases ok

def collection (ok : accepts n m = true) : Collection m m :=
  (compile n m).get (Bool.and_eq_true_iff.mp ok).2

theorem closed (ok : accepts n m = true) : Verified m (specs (collection ok)) :=
  verified _ (present ok) (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2)

def declarations (src : String) : Module :=
  match Flow.parse src with
  | .ok ds => ds
  | .error _ => []

theorem binding {src : String} (ok : accepts n (declarations src) = true) :
    Flow.parse src = .ok (declarations src) := by
  have nonempty := present ok
  unfold declarations at nonempty ⊢
  cases parsed : Flow.parse src with
  | ok => rfl
  | error => rw [parsed] at nonempty; exact False.elim (nonempty rfl)

theorem automatic {src : String} (ok : accepts n (declarations src) = true) :
    ModuleResult src (declarations src) (specs (collection ok)) :=
  (closed ok).result (binding ok)

/-- Each row contains the actual positional arguments, in declaration
order, and the corresponding predicted completion. -/
def predictions (input : InputsByName) : {ds : Module} → Collection m ds → List (List Val × Reply)
  | _, .nil => []
  | d::_, .cons p rest =>
    (Arguments.pack d.params input,Exponent.result (p.code.compute input)) :: predictions input rest

variable {input : InputsByName} {vs : List Val} {out : Reply}

theorem predicted (all : Collection m ds) (hit : Module.entryAt (predictions input all) i = some (vs,out)) :
    ∃ (d : Flow.Decl) (p : Procedure m d), Module.entryAt ds i = some d ∧
      Module.entryAt (specs all) i = some (contract p) ∧
      vs = Arguments.pack d.params input ∧ out = Exponent.result (p.code.compute input) := by
  induction all generalizing i with
  | nil => cases hit
  | cons p _ ih =>
    cases i with
    | zero => cases hit; exact ⟨_,p,rfl,rfl,rfl,rfl⟩
    | succ j => exact ih (i := j) hit

theorem execution (ok : accepts n m = true)
    (hit : Module.entryAt (predictions input (collection ok)) i = some (vs,out))
    (s : World) (r : Val) (extra : List Val) :
    Runs (system m) (.send (.invoke (i+1) r (vs ++ extra))) s out s := by
  obtain ⟨d,p,found,listed,rfl,rfl⟩ := predicted _ hit
  have call := (closed ok).correct (id := i+1) (fn := d) (c := contract p)
    (s := s) (r := r) (args := Arguments.pack d.params input ++ extra)
    found listed ⟨input,extra,rfl⟩
  obtain ⟨value,t,good,actual⟩ := call.unique
  refine (actual _ _).mpr ⟨(good.1.2 input extra rfl).symm,?_⟩
  have heap := good.1.1
  obtain ⟨frames,receiver⟩ := good.2
  cases t
  cases s
  cases heap
  cases frames
  cases receiver
  rfl

end JsProof.JSCert.FlowBridge.Assembly
