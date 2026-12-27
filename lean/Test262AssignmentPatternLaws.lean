import Test262AssignmentPatternRun

/-!
Explicitly require the non-writable own data slot, unchanged ordinary
prototype, both source reads, result identity and all comparisons.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentPattern
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Compound.Property (Expression)
open CompoundAccess (require_eq)
open AssignmentVariable (Expr Command Link Steps)

variable {p : Program} {strict : Bool} {v : V} {h t : World} {field : Text} {checks : Checks}

theorem own_field (ok : define p h = some (.normal v,t)) :
    ∃ id desc u obj, v = .object id ∧
      Objects.Properties.defineProperty .object CompoundWrite.descriptorHooks
        u u.nodes.length (.object id) (.string p.field) desc = some (.normal v,t) ∧
      t.node id = some obj ∧ obj.own (.string p.field) = some (.data p.data false false false) ∧
      obj.prototype = some ObjectBox.Brand.ordinary.prototype := by
  unfold define at ok
  obtain ⟨⟨status,_⟩,step,ok⟩ := unpack ok
  cases status <;> try cases ok
  obtain ⟨_,same,ok⟩ := unpack ok
  obtain ⟨o,node,ok⟩ := unpack ok
  obtain ⟨_,own,ok⟩ := unpack ok
  obtain ⟨_,proto,done⟩ := unpack ok
  cases done
  exact ⟨_,_,_,_,of_decide_eq_true (guarded same),step,node,
    of_decide_eq_true (guarded own),of_decide_eq_true (guarded proto)⟩

def ReadAndAssigned (strict : Bool) (field : Text) (obj : ObjectId) (name : String)
    (h t : World) : Prop :=
  ∃ start last value, Link strict (.binding name) h start last value t ∧
    Get CompoundAccess.plain.calls start obj (.string field) (.object obj) start.nodes.length
      (.normal value,last)

def Repeated (strict : Bool) (field : Text) (h : World) (v : V) (t : World) : Prop :=
  ∃ obj u w, v = .object obj ∧
    AssignmentVariable.read strict "value" h = some (.normal (.object obj),u) ∧
    ReadAndAssigned strict field obj "x" u w ∧ ReadAndAssigned strict field obj "y" w t

theorem pair_iff : pair strict field h = some (.normal v,t) ↔ Repeated strict field h v t := by
  unfold pair
  constructor
  · intro ok
    obtain ⟨⟨status,_⟩,read,ok⟩ := unpack ok
    cases status <;> try cases ok
    rename_i receiver
    cases receiver <;> try cases ok
    obtain ⟨⟨first,_⟩,run,ok⟩ := unpack ok
    cases first <;> try cases ok
    obtain ⟨⟨second,_⟩,ran,ok⟩ := unpack ok
    cases second <;> try cases ok
    obtain ⟨_,_,x,readX⟩ := AssignmentVariable.link_iff.mp run
    obtain ⟨_,_,y,readY⟩ := AssignmentVariable.link_iff.mp ran
    exact ⟨_,_,_,rfl,read,⟨_,_,_,x,get_iff.mpr readX⟩,⟨_,_,_,y,get_iff.mpr readY⟩⟩
  · rintro ⟨_,_,_,rfl,read,⟨_,_,_,x,readX⟩,⟨_,_,_,y,readY⟩⟩
    refine repack read (repack (AssignmentVariable.link_iff.mpr ⟨_,_,x,get_iff.mp readX⟩) ?_)
    exact repack (AssignmentVariable.link_iff.mpr ⟨_,_,y,get_iff.mp readY⟩) rfl

def Round (strict : Bool) (field : Text) (h : World) (checks : Checks) (t : World) : Prop :=
  ∃ u w v z, Link strict (.binding "result") h u w v z ∧ Repeated strict field u v w ∧
    AssignmentVariable.Steps strict z (assertions checks) t

theorem assign_iff : assign strict field h checks = some t ↔ Round strict field h checks t := by
  unfold assign
  constructor
  · intro ok
    obtain ⟨⟨status,_⟩,run,rest⟩ := unpack ok
    cases status <;> try cases rest
    obtain ⟨_,_,link,got⟩ := AssignmentVariable.link_iff.mp run
    exact ⟨_,_,_,_,link,pair_iff.mp got,AssignmentVariable.steps_iff.mp rest⟩
  · rintro ⟨_,_,_,_,link,repeated,rest⟩
    exact repack (AssignmentVariable.link_iff.mpr ⟨_,_,link,pair_iff.mpr repeated⟩)
      (AssignmentVariable.steps_iff.mpr rest)
end JsProof.Test262.AssignmentPattern
