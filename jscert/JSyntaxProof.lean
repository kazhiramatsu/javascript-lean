import JInitialProof
import JMoreProof
namespace JsProof.JSCert.Typed.Total
open Concrete
set_option maxHeartbeats 4000000

theorem headOk {xs : List T} {d : T} (h : xs.all T.ok = true) (hd : d.ok = true) :
    (xs.headD d).ok = true := by
  cases xs with
  | nil => exact hd
  | cons a l => exact List.all_eq_true.mp h a (by simp)

theorem children {x : T} {xs : List T} (h : xs.all T.ok = true) (hx : x ∈ xs) :
    x.ok = true := List.all_eq_true.mp h _ hx

theorem annotateOk (s : T) (ls0 : List T) (x : T) (hs : s.ok = true)
    (hl : ls0.all T.ok = true) (h : x.ok = true) : (annotate s ls0 x).ok = true := by
  cases heq : x with
  | node k xs =>
    rw [heq] at h
    have hx : xs.all T.ok = true := goodArgs h
    let b := if k == "prog_intro" && xs.head? == some yes then yes else s
    let more := if k == "stat_label" then T.node "label_string" [xs.headD absent] :: ls0 else []
    let ys := xs.map (annotate b more)
    have hb : b.ok = true := by unfold b; split; simp [yes,flag,T.ok]; exact hs
    have hm : more.all T.ok = true := by
      unfold more
      split
      · simp only [List.all_cons,List.all_nil,Bool.and_true,T.ok,headOk hx (d:=absent) (goodAtom _),hl]
      · rfl
    have hy : (T.node k ys).ok = true := by
      simp only [T.ok,List.all_eq_true]
      intro y mem
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
      exact annotateOk b more z hb hm (children hx hz)
    rw [annotate]
    dsimp only
    split
    · exact h
    split
    · exact setOK 0 hy hb
    split
    · apply setOK 0 hy
      have hh := goodArgs (headOk hx (d:=nilV) (goodAtom _))
      split
      · simp only [ls,T.ok,List.all_cons,goodAtom,emptyLab,hh,Bool.and_true]
      · simp only [ls,T.ok,List.all_cons,goodAtom,emptyLab,hl,Bool.and_true]
    · exact hy
  | _ => simp_all [annotate,T.ok]
termination_by sizeOf x
decreasing_by rw [heq]; simp only [T.node.sizeOf_spec]; have := List.sizeOf_lt_of_mem hz; omega

inductive Below : T → T → Prop where
  | same : Below x x
  | child : y ∈ xs → Below z y → Below z (.node k xs)

def VarShape (x : T) : Prop :=
  ∀ k xs, Below (.node k xs) x → (k = "stat_var_decl" ∨ k = "stat_for_var") →
    ∀ l : T, xs[if k == "stat_var_decl" then 0 else 1]? = some l → ∀ a ∈ l.args, 0 < a.args.length

theorem varsOK (x : T) (h : x.ok = true) (g : VarShape x) :
    (collectVars x).all T.ok = true := by
  cases heq : x with
  | node k xs =>
    rw [heq] at h
    have hx : xs.all T.ok = true := goodArgs h
    rw [heq] at g
    have sub : (xs.flatMap collectVars).all T.ok = true := by
      simp only [List.all_eq_true]
      intro a ha
      obtain ⟨y,hy,mem⟩ := List.mem_flatMap.mp ha
      exact children (varsOK y (children hx hy) (fun i ys b => g i ys (.child hy b))) mem
    have names (hk : k = "stat_var_decl" ∨ k = "stat_for_var") (l : T) (hl : xs[if k == "stat_var_decl" then 0 else 1]? = some l) :
        (l.args.map (·.atN 0)).all T.ok = true := by
      simp only [List.all_eq_true]
      intro a ha
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
      exact okAt (children (goodArgs (children hx (List.mem_of_getElem? hl))) hp) (g k xs .same hk l hl p hp)
    rw [collectVars.eq_def]
    dsimp only
    split
    · exact names (Or.inl rfl) _ rfl
    · rw [List.all_append,names (Or.inr rfl) _ rfl,sub]; rfl
    · rw [List.all_cons,sub]; simp [List.all_cons] at hx; simpa using hx.2.1
    · rfl
    · rfl
    · exact sub
  | _ => simp [collectVars]
termination_by sizeOf x
decreasing_by rw [heq]; simp only [T.node.sizeOf_spec]; have := List.sizeOf_lt_of_mem hy; omega

theorem funcsOK {x : T} (h : x.ok = true) (n : 1 < x.args.length) :
    (ls ((x.atN 1).args.filterMap fun e =>
      if e.tag == "element_func_decl" then some (.node "funcdecl_intro" e.args) else none)).ok = true := by
  simp only [ls,T.ok,List.all_eq_true]
  intro y hy
  obtain ⟨e,he,g⟩ := List.mem_filterMap.mp hy
  split at g
  · cases g
    exact (show (T.node "funcdecl_intro" e.args).ok = true by
      simp only [T.ok]; exact goodArgs (children (goodArgs (okAt h n)) he))
  · contradiction
end JsProof.JSCert.Typed.Total
