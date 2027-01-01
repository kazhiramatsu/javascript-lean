import JSiteArguments

/-!
Executable argument unpacking on any clean typed input. Invalid candidate
bindings cause a failed operation, not a true predicate. The successful
predicate fixes the whole candidate vector, including the padding.
-/
namespace JsProof.JSCert.Typed.Arguments
open Concrete Total
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option backward.match.sparseCases false

theorem asList (vs : List T) (h : ∀ v ∈ vs, Has .t_value v ∧ v.ok = true) :
    Has (.seq .t_value) (ls vs) := by
  induction vs with
  | nil => exact (F.nil_0 (a := .t_value)).property
  | cons v vs ih =>
    have head := h v (.head _)
    have tail := ih (fun w p => h w (.tail _ p))
    have ts : (ls vs).ok = true := by
      simp only [ls,T.ok]
      exact List.all_eq_true.mpr (fun z p => (h z (.tail _ p)).2)
    have e : op {} "::" [v,ls vs] = ls (v :: vs) := by
      have r := r47
      unfold route at r
      simp [op,head.2,ts,r]
      <;> rfl
    rw [← e]
    exact (F.sym47 ⟨_,head.1⟩ ⟨_,tail⟩).property

theorem headInfo (x : Values) (ok : Safe x) :
    Has .t_value (x.val.args.headD undef) ∧ (x.val.args.headD undef).ok = true := by
  cases eq : x.val.args with
  | nil =>
    have zero := (F.value_prim_1 F.undef_0).property
    rw [Site.undefValue] at zero
    exact ⟨zero,by simp [undef,T.ok]⟩
  | cons a t => exact elements x ok a (by rw [eq]; exact .head _)

def front (x : Values) (ok : Safe x) : Argument :=
  ⟨x.val.args.headD undef, (headInfo x ok).1⟩

def remaining (x : Values) (ok : Safe x) : Values :=
  ⟨ls x.val.args.tail, asList _ fun _ p => elements x ok _ (List.mem_of_mem_tail p)⟩

theorem frontSafe (x : Values) (ok : Safe x) : Safe (front x ok) :=
  safe _ (headInfo x ok).2

theorem tailSafe (x : Values) (ok : Safe x) : Safe (remaining x ok) := by
  apply safe
  simp only [remaining,ls,T.ok]
  exact List.all_eq_true.mpr fun v p => (elements x ok v (List.mem_of_mem_tail p)).2

theorem split_correct (x : Values) (ok : Safe x) :
    Split x.val.args (front x ok).val (remaining x ok).val.args :=
  split_iff.mpr ⟨rfl,rfl⟩

theorem pair_iff (x : Values) (ok : Safe x) (a : Argument) (tail : Values) :
    holds (F.arguments_first_and_rest_2 x (F.sym42 a tail)) ↔
      a = front x ok ∧ tail = remaining x ok := by
  rw [rest_iff]
  constructor
  · rintro ⟨_,_,eq⟩
    change op {} "," [a.val,tail.val] = .node "," [(front x ok).val,(remaining x ok).val] at eq
    have fields := ((Site.node_iff (xs:=[a.val,tail.val]) r42 _ _).mp eq).2.1
    simp only [List.cons.injEq] at fields
    exact ⟨Subtype.ext fields.1,Subtype.ext fields.2.1⟩
  · rintro ⟨rfl,rfl⟩
    have a := (frontSafe x ok).2
    have b := (tailSafe x ok).2
    exact ⟨ok,total_sym42 _ _ a b,
      (Site.node_iff (xs:=[(front x ok).val,(remaining x ok).val]) r42 _ _).mpr
        ⟨rfl,rfl,by simp [a,b]⟩⟩

def fill : (n : Nat) → (x : Values) → Safe x → List Argument
  | 0, _, _ => []
  | n+1, x, ok => front x ok :: fill n (remaining x ok) (tailSafe x ok)

def collect : List Argument → Values
  | [] => F.nil_0
  | a :: t => F.sym47 a (collect t)

def Cells : List Argument → Prop
  | [] => Safe (@F.nil_0 .t_value)
  | a :: t => Safe (F.sym47 a (collect t)) ∧ Safe a ∧ Cells t

theorem collect_safe {vs : List Argument} (h : Cells vs) : Safe (collect vs) := by
  cases vs with
  | nil => exact h
  | cons => exact h.1

theorem collect_cells {vs : List Argument} (h : Safe (collect vs)) : Cells vs := by
  induction vs with
  | nil => exact total_nil_0
  | cons a t ih =>
    have children := Site.inputs "::" [a.val,(collect t).val] h.2
    exact ⟨h,safe _ (Site.first children),ih (safe _ (Site.first (Site.rest children)))⟩

theorem fill_safe (n : Nat) (x : Values) (ok : Safe x) : Cells (fill n x ok) := by
  induction n generalizing x with
  | zero => exact total_nil_0
  | succ n ih =>
    have head := frontSafe x ok
    have tail := ih (remaining x ok) (tailSafe x ok)
    exact ⟨total_sym47 _ _ head.2 (collect_safe tail).2,head,tail⟩

theorem collect_val {vs : List Argument} (h : Cells vs) :
    (collect vs).val = ls (vs.map Subtype.val) := by
  induction vs with
  | nil => rfl
  | cons a t ih =>
    have clean := (collect_safe h.2.2).2
    have r := r47
    unfold route at r
    change op {} "::" [a.val,(collect t).val] = _
    simp only [op,List.all_cons,List.all_nil,h.2.1.2,clean,List.length_cons,List.length_nil,r,
      Bool.and_true,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    change ls (a.val :: (collect t).val.args) = _
    rw [ih h.2.2]
    rfl

theorem fill_val (n : Nat) (x : Values) (ok : Safe x) :
    (fill n x ok).map Subtype.val = padded x.val.args n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [fill,List.map_cons,ih]; rfl

theorem vector_ext {as bs : List Argument} (e : as.map Subtype.val = bs.map Subtype.val) : as = bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all
  | cons a as ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      simp only [List.map_cons,List.cons.injEq] at e
      rw [show a = b from Subtype.ext e.1,ih e.2]

theorem chosen (n : Nat) (x : Values) (ok : Safe x) :
    holds (F.arguments_from_2 x (collect (fill n x ok))) := by
  have cells := fill_safe n x ok
  apply (from_iff _ _).mpr
  refine ⟨ok,collect_safe cells,?_⟩
  rw [collect_val cells,fill_val]
  exact extract _ _

theorem vector_iff (x : Values) (ok : Safe x) (vs : List Argument) :
    holds (F.arguments_from_2 x (collect vs)) ↔ vs = fill vs.length x ok := by
  constructor
  · intro h
    obtain ⟨_,clean,matched⟩ := (from_iff _ _).mp h
    rw [collect_val (collect_cells clean)] at matched
    apply vector_ext
    rw [fill_val]
    simpa only [ls, T.args, List.length_map] using (prefix_iff.mp matched)
  · intro e
    rw [e]
    exact chosen _ _ _

theorem selected (n : Nat) (x : Values) (ok : Safe x) :
    holds (F.arguments_from_2 x (collect (fill n x ok))) ∧
    Safe (F.arguments_from_2 x (collect (fill n x ok))) ∧ Cells (fill n x ok) :=
  ⟨chosen n x ok, safe _ (Site.positive (chosen n x ok)),fill_safe n x ok⟩

/-- Invalid candidates can be manufactured without an invalid source
argument. They are rejected by the original positive guard, even for
the missing-argument case. -/
theorem invalidCandidate :
    ∃ (x : Values) (v : Argument), Safe x ∧ v.val.ok = false ∧
      (F.arguments_from_2 x (F.sym47 v F.nil_0)).val = .fault "arguments_from" ∧
      ¬ holds (F.arguments_from_2 x (F.sym47 v F.nil_0)) ∧
      ¬ holds (F.arguments_first_and_rest_2 x (F.sym42 v F.nil_0)) := by
  obtain ⟨a,_,bad,_⟩ := Stored.trackedFault
  let v := F.attributes_accessor_get_1 a
  let x := @F.nil_0 .t_value
  have err : v.val.ok = false := by
    change (op {} "attributes_accessor_get" [a.val]).ok = false
    simp [op,bad,T.ok]
  have list : (F.sym47 v x).val.ok = false := by
    change (op {} "::" [v.val,x.val]).ok = false
    simp [op,err,T.ok]
  have pair : (F.sym42 v x).val.ok = false := by
    change (op {} "," [v.val,x.val]).ok = false
    simp [op,err,T.ok]
  refine ⟨x,v,total_nil_0,err,?_,rejects_failure _ _ (.inr list),?_⟩
  · change op {} "arguments_from" [x.val,(F.sym47 v x).val] = _
    simp [op,list]
  · intro h
    exact Bool.false_ne_true (pair.symm.trans ((rest_iff _ _).mp h).2.1.2)

end JsProof.JSCert.Typed.Arguments
