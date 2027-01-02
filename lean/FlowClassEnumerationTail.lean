import FlowClassEnumeration

/-! The Created relation fixes every pre-existing node and the first new
    node. It does not constrain a suffix beyond that node. Characterize the
    suffix explicitly and recover the executable operation at the empty tail. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.Enumeration
open Objects
open Linear (Code effect sequence machine)
variable {S : Type}

def extended (h : Heap S) (suffix : List Object) : Heap S :=
  {h with nodes := h.nodes ++ suffix}

theorem kept {h : Heap S} {i o} (hit : h.node i = some o) (suffix : List Object) :
    (extended h suffix).node i = some o := by
  rcases h with ⟨ns,state⟩
  induction ns generalizing i with
  | nil => cases i <;> cases hit
  | cons a more ih =>
    cases i with
    | zero => exact hit
    | succ i => exact ih hit

theorem suffix {S : Type} (a b : List Object) (h : S) (o : Object)
    (before : ∀ i v, (Heap.mk a h).node i = some v → (Heap.mk b h).node i = some v)
    (last : (Heap.mk b h).node a.length = some o) :
    ∃ rest, b = (a ++ [o]) ++ rest := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => cases last
    | cons v rem =>
      have eq : v = o := Option.some.inj last
      subst v
      exact ⟨rem,rfl⟩
  | cons v a ih =>
    have head := before 0 v rfl
    cases b with
    | nil => cases head
    | cons u b =>
      have eq : u = v := Option.some.inj head
      subst u
      obtain ⟨rest,rfl⟩ := ih b (fun i w ok => before (i+1) w ok) last
      exact ⟨rest,rfl⟩

def withTail (factory : Arrays.Factory S) (vs : List Objects.Value) (suffix : List Object) :
    Code (Heap S) ObjectId :=
  (create factory vs).bind fun i => .read fun h => .write (extended h suffix) (.done i)

theorem empty_tail {factory : Arrays.Factory S} {vs h i t} :
    Runs machine (withTail factory vs []) h i t ↔
      Enumerate.create factory h vs = some (i,t) := by
  rw [Linear.runs_iff,withTail,sequence,create_effect]
  cases Enumerate.create factory h vs with
  | none => rfl
  | some out =>
    rcases out with ⟨id,u⟩
    have same : extended u [] = u := by rw [extended,List.append_nil]
    change some (id,extended u []) = _ ↔ _
    rw [same]

theorem withTail_iff {factory : Arrays.Factory S} {vs h i t} :
    (∃ rest, Runs machine (withTail factory vs rest) h i t) ↔
      Enumerate.Created factory h vs i t := by
  constructor
  · rintro ⟨rest,ran⟩
    rw [Linear.runs_iff,withTail,sequence,create_effect] at ran
    obtain ⟨⟨id,u⟩,made,last⟩ := Assign.bind_some_iff.mp ran
    change some (id,extended u rest) = some (i,t) at last
    cases last
    obtain ⟨eq,fresh,⟨o,hit,built⟩,prior,brand⟩ := Enumerate.created made
    exact ⟨eq,fresh,⟨o,kept hit rest,built⟩,fun yes => kept (prior yes) rest,brand⟩
  rintro ⟨rfl,_,⟨o,hit,built⟩,prior,brand⟩
  obtain ⟨rest,nodes⟩ := suffix h.nodes t.nodes h.extra o (fun _ _ yes => prior yes) hit
  refine ⟨rest,?_⟩
  rw [Linear.runs_iff,withTail,sequence,create_effect,Enumerate.create,built]
  have same : t = Heap.mk ((h.nodes ++ [o]) ++ rest) (factory.brand h.nodes.length h.extra) := by
    rw [← nodes,← brand]
  rw [same]
  rfl

end JsProof.Flow.Enumeration
