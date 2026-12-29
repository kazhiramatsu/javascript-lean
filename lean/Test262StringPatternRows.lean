import Test262StringPatternValues

/-! Every comparison calls the String method anew. The result array
and the expected operand are then read on the resulting heap. The
guard uses JavaScript strict equality, including the Number rules. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.StringPatternValues
open Objects
open StringScripts (World)
open StringPattern (Pattern)

structure Row where
  regexp : Pattern
  field : Field
  want : Expected
  deriving Lean.ToExpr

def compare (f : Frame) (i : Nat) (h : World) (r : Row) : Option World := do
  let (.object a,t) ← StringPattern.call .matching f.caller h r.regexp | none
  let x ← read t a (r.field.key i)
  let y ← expected f t i r.want
  guard (ArraySearch.equal .indexOf x y)
  return t

def Compared (f : Frame) (i : Nat) (h : World) (r : Row) (t : World) : Prop :=
  ∃ a x y, StringPattern.Called .matching f.caller h r.regexp (.object a) t ∧
    Read t a (r.field.key i) x ∧ ExpectedValue f t i r.want y ∧
    ArraySearch.equal .indexOf x y = true

theorem compared (ok : compare f i h r = some t) : Compared f i h r t := by
  obtain ⟨⟨v,u⟩,call,ok⟩ := Assign.bind_some_iff.mp ok
  cases v with
  | object a =>
    obtain ⟨x,left,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨y,right,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,pass,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact ⟨a,x,y,StringPattern.called call,read_ok left,expected_ok right,GeneratorMeta.guarded pass⟩
  | _ => cases ok

def indexRow (p : Pattern) : Row := ⟨p,.cursor,.array .cursor⟩

theorem both_reads (ok : Compared f i h (indexRow p) t) :
    ∃ a b x y, f.table = some b ∧
      StringPattern.Called .matching f.caller h p (.object a) t ∧
      Read t a (Assign.indexKey i) x ∧ Read t b.id (Assign.indexKey i) y ∧
      ArraySearch.equal .indexOf x y = true := by
  obtain ⟨a,x,y,called,lhs,rhs,same⟩ := ok
  cases rhs with
  | array present got => exact ⟨_,_,_,_,present,called,lhs,got,same⟩

end JsProof.Test262.StringPatternValues
