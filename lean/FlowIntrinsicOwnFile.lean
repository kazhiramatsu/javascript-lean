import FlowIntrinsicOwnExec

/-!
Own descriptors from a parsed var declaration with an optional alias
for Script this. The initial slot and post-instantiation globals are
universal premises. Strictness affects lexing and the effective source;
ordinary successful writes to the declared vars are shared by both modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntrinsicOwnComposition
open Objects IntrinsicOwn IntrinsicPlans
open GeneratorMeta (V key flag ascii)
open Flow (Runs)
variable {S A B : Type} {h t u : Heap S} {i j gl proto : ObjectId}
  {k : Key} {v x : V} {o : Object} {d : Descriptor} {b : Bool}
  {p : IntrinsicOwn.Program} {site : Address} {a : Assertion}
  {callable : ObjectId → Prop} {xs ys : List Assertion}
variable {sys : Machine S}

theorem executed_iff (sep : p.separate = true) (vars : Declared p h gl)
    (atSite : HasSlot h i p.site.key d) (valid : WellFormed callable d) :
    (∃ t, Trace (program p gl i proto) h () t) ↔ Executed p callable h gl i proto d := by
  constructor
  · rintro ⟨post,ran⟩
    obtain ⟨j,⟨before,allocated,a,b,c,e,f,g,x,y,z,slot⟩,seen⟩ :=
      (program_iff sep vars atSite valid).mp ran
    exact ⟨before,j,allocated,post,a,b,c,e,f,g,x,y,z,slot,seen⟩
  · rintro ⟨before,j,allocated,post,a,b,c,e,f,g,x,y,z,slot,seen⟩
    exact ⟨post,(program_iff sep vars atSite valid).mpr
      ⟨j,⟨before,allocated,a,b,c,e,f,g,x,y,z,slot⟩,seen⟩⟩

theorem append (sep : p.separate = true) (vars : Declared p h gl)
    (atSite : HasSlot h i p.site.key d) (valid : WellFormed callable d) :
    Trace (program {p with checks := xs ++ ys} gl i proto) h () t ↔
      ∃ j, Trace (setup p gl i proto) h j t ∧ Trace (assertions p.site i j xs) t () t ∧
        Trace (assertions p.site i j ys) t () t := by
  change Trace ((setup p gl i proto).bind (fun j => assertions p.site i j (xs ++ ys))) h () t ↔ _
  rw [bind_iff]
  constructor
  · rintro ⟨j,_,made,all⟩
    have ready := (setup_iff sep vars atSite).mp (trace_iff.mp made)
    obtain ⟨first,rest⟩ := (shared_heap ready.result valid).mp all
    cases ((assertions_iff ready.result valid).mp (trace_iff.mp rest)).2
    exact ⟨j,made,first,rest⟩
  · rintro ⟨j,made,first,rest⟩
    exact ⟨j,t,made,IntrinsicPlans.append.mpr ⟨t,first,rest⟩⟩

def Executes (p : IntrinsicOwn.Program) (shape : Shape) : Prop :=
  ∀ (S : Type) (callable : ObjectId → Prop) (h : Heap S) (gl i proto : ObjectId)
    (d : Descriptor), Declared p h gl → HasSlot h i p.site.key d →
      shape.Matches d → WellFormed callable d → ∃ t, Trace (program p gl i proto) h () t

theorem executes_iff {shape : Shape} (sep : p.separate = true) :
    Executes p shape ↔ p.Executes shape := by
  constructor
  · exact fun run _ _ _ _ _ _ _ vars own matched valid =>
      (executed_iff sep vars own valid).mp (run _ _ _ _ _ _ _ vars own matched valid)
  · exact fun run _ _ _ _ _ _ _ vars own matched valid =>
      (executed_iff sep vars own valid).mpr (run _ _ _ _ _ _ _ vars own matched valid)

def File (p : IntrinsicOwn.Program) : Prop :=
  p.checks.isEmpty = false ∧ p.separate = true ∧
    ∃ origin, p.origin = some origin ∧ Executes p origin.shape

theorem file_iff : File p ↔ p.Success :=
  and_congr_right fun _ => and_congr_right fun sep => exists_congr fun _ =>
    and_congr_right fun _ => executes_iff sep

/-- A small represented heap even when the global is also the holder.
Only the declared slots and the chosen descriptor are modeled. -/
theorem sample (sep : p.separate = true) (d : Descriptor) :
    ∃ h : Heap Unit, Declared p h 0 ∧ HasSlot h 0 p.site.key d := by
  let obj := (({} : Object).put p.site.key d).put p.localKey (slot .undef)
  have var : obj.own p.localKey = some (slot .undef) := Object.own_put _ _ _
  rw [Program.separate,Bool.and_eq_true] at sep
  have held : obj.own p.site.key = some d :=
    (Object.own_put_other _ (of_decide_eq_true sep.1) _).trans (Object.own_put _ _ _)
  cases alias : p.aliasKey with
  | none =>
    refine ⟨⟨[obj,{}],()⟩,⟨⟨obj,rfl,var⟩,?_⟩,obj,rfl,held⟩
    intro k eq; rw [alias] at eq; cases eq
  | some a =>
    rw [alias] at sep
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp sep.2
    let next := obj.put a (slot .undef)
    refine ⟨⟨[next,{}],()⟩,⟨⟨next,rfl,?_⟩,?_⟩,next,rfl,?_⟩
    · exact (Object.own_put_other _ (Ne.symm (of_decide_eq_true left)) _).trans var
    · intro k eq; rw [alias] at eq; cases eq
      exact ⟨next,rfl,Object.own_put ..⟩
    · exact (Object.own_put_other _ (of_decide_eq_true right) _).trans held

theorem realized (ok : File p) :
    ∃ h t : Heap Unit, Trace (program p 0 0 1) h () t := by
  obtain ⟨_,sep,origin,_,run⟩ := ok
  obtain ⟨h,vars,own⟩ := sample sep origin.shape.sample
  exact ⟨h,run Unit (fun _ => True) h 0 0 1 _ vars own (Shape.sample_matches _)
    (fun _ _ _ _ _ => trivial)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ IntrinsicOwn.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => file_iff

theorem pass {src header body : String} {ts : IntrinsicOwn.Tokens} {p : IntrinsicOwn.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  pass_iff.mpr (IntrinsicOwn.pass bind comment lex read checked strict)

end JsProof.Test262.IntrinsicOwnComposition
