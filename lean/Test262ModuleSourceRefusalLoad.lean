import Test262ModuleSourceRefusalScript

/-!
The three dependency forms share a loading failure. The root's
ordinary dynamic import loads a self-importing dependency first. A
second specifier is refused by this Test262 host. Its non-SyntaxError
preempts the missing binding that would have failed during linking.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleSourceRefusal
open Modules (File)
open JsProof.Test262.Runtime (Tokens)
open ModuleAsync.Read (take)
open DynamicSource (Phase)
open ModuleSourceBinding.Read (Parsed parsed)

def denied := "<do not resolve>"

structure Demand where
  phase : Phase
  alias : String
  specifier : String
  beforeSource : Bool
  beforeName : Bool
  deriving Repr, DecidableEq

structure Importer where
  side : String
  entries : List Demand
  deriving Repr

structure Trap where
  path : String
  missing : String
  deriving Repr

namespace Read

-- In the first production "source" is the ordinary default binding.
-- The second production admits "source" or "from" as the local name.
def demand (ts : Tokens) : Option (Demand × Tokens) := do
  match ← take [.word "import"] ts with
  | ⟨.word x,b⟩ :: ⟨.word "from",_⟩ :: ⟨.str s,_⟩ :: ⟨.semi,_⟩ :: rest =>
    guard (Realm.available x)
    return (⟨.evaluation,x,← Modules.Parse.ascii s,false,b⟩,rest)
  | ⟨.word "source",a⟩ :: ⟨.word x,b⟩ :: ⟨.word "from",_⟩ ::
      ⟨.str s,_⟩ :: ⟨.semi,_⟩ :: rest =>
    guard (Realm.available x)
    return (⟨.source,x,← Modules.Parse.ascii s,a,b⟩,rest)
  | _ => none

def importer (ts : Tokens) : Option Importer := do
  let ⟨.str s,_⟩ :: ⟨.semi,_⟩ :: t ← take [.word "import"] ts | none
  let path ← Modules.Parse.ascii s
  let (a,t) ← demand t
  if t.isEmpty then return ⟨path,[a]⟩
  let (b,[]) ← demand t | none
  guard (a.alias != b.alias)
  return ⟨path,[a,b]⟩

def trap (ts : Tokens) : Option Trap := do
  let ⟨.word x,_⟩ :: t ← take [.word "import",.lc] ts | none
  guard (Realm.available x)
  let (name,[]) ← ModuleSourceBinding.Read.fromFile (← take [.rc] t) | none
  return ⟨name,x⟩

end Read

def Trap.table (t : Trap) : Modules.Table :=
  [(t.path,.valid (Modules.record [.request {name:=t.path} (.named t.missing t.missing)]))]

def Trap.goal (t : Trap) := Modules.Goal.query [] ⟨t.path,t.missing⟩

inductive Kind where
  | ordinary
  | phased
  | multiline
  deriving Repr, DecidableEq

def Kind.phase : Kind → Phase
  | .ordinary => .evaluation
  | _ => .source

def spelling (kind : Kind) (d : Demand) : Bool :=
  decide (d.phase = kind.phase) && decide (d.specifier = denied)

def layout (kind : Kind) (i : Importer) : Bool :=
  i.entries.all (spelling kind) &&
    match kind,i.entries with
    | .ordinary,[a,b] | .phased,[a,b] => a.alias == "source" && b.alias == "from"
    | .multiline,[d] => d.beforeSource && d.beforeName
    | _,_ => false

structure Checked (kind : Kind) (i : Importer) : Prop where
  shape : layout kind i = true
  existsEntry : i.entries ≠ []
  requests : ∀ d ∈ i.entries, d.phase = kind.phase ∧ d.specifier = denied

private theorem each {kind : Kind} {d : Demand} {ds : List Demand}
    (h : ds.all (spelling kind) = true) (m : d ∈ ds) : spelling kind d = true := by
  induction ds with
  | nil => cases m
  | cons x xs ih =>
    rw [List.all_cons] at h
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp h
    cases m with
    | head => exact head
    | tail _ hit => exact ih tail hit

theorem checked {kind i} (h : layout kind i = true) : Checked kind i := by
  refine ⟨h,?_,?_⟩
  · intro empty
    unfold layout at h
    rw [empty] at h
    cases kind <;> cases h
  · intro d hit
    have good := each (Bool.and_eq_true_iff.mp h).1 hit
    obtain ⟨p,s⟩ := Bool.and_eq_true_iff.mp good
    exact ⟨of_decide_eq_true p,of_decide_eq_true s⟩

-- Identical module requests within a single dependency are collapsed.
def requests (i : Importer) :=
  (Phase.evaluation,i.side) :: (i.entries.map fun d => (d.phase,d.specifier)).eraseDups

theorem order {kind i} (h : Checked kind i) :
    requests i = [(.evaluation,i.side),(kind.phase,denied)] := by
  have ok := h.shape
  unfold layout at ok
  have tail := (Bool.and_eq_true_iff.mp ok).2
  cases eq : i.entries with
  | nil => exact False.elim (h.existsEntry eq)
  | cons a xs =>
    obtain ⟨pa,sa⟩ := h.requests a (by rw [eq]; exact .head _)
    cases xs with
    | nil => rw [requests,eq]; simp only [List.map_cons,List.map_nil,pa,sa]; rfl
    | cons b ys =>
      obtain ⟨pb,sb⟩ := h.requests b (by rw [eq]; exact .tail _ (.head _))
      cases ys with
      | nil =>
        rw [requests,eq]
        simp only [List.map_cons,List.map_nil,pa,pb,sa,sb]
        cases kind <;> rfl
      | cons =>
        rw [eq] at tail
        cases kind <;> cases tail

inductive Status where
  | denied (reason : Nat)
  | linked
  | syntaxError
  deriving Repr, DecidableEq

abbrev Host := Phase → String → Option Nat

def load (host : Host) (link : σ → Status × σ) (state : σ) :
    List (Phase × String) → Status × σ
  | [] => link state
  | (phase,path) :: more =>
    match host phase path with
    | some error => (.denied error,state)
    | none => load host link state more

theorem preempt {kind i} (h : Checked kind i) (host : Host) (link : σ → Status × σ)
    (state : σ) (first : host .evaluation i.side = none) {reason : Nat}
    (second : host kind.phase denied = some reason) :
    load host link state (requests i) = (.denied reason,state) := by
  rw [order h,load,first]
  simp only [load,second]

end JsProof.Test262.ModuleSourceRefusal
