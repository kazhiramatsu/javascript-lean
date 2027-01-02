import FlowClassRegExpSetBranches

/-! Both nonstateful matchers perform Get(lastIndex) and ToNumber first,
    even when the selected offset is always zero. Named references then
    require forward ranges before publication of groups. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.PatternActions
open Objects
open Values (Text Number)
open ObjectEffect (Code next chain)
open Effect (Implements)
open RegExpCore (Hit Matcher AnswerId)
open RegExpUnit (Ops)
open RegExpNamedContext (alphabet restore)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : Ops S}

def propertyRun (m : Methods S Q R) (ops : Ops S) (p : RegExpProperty.Rule)
    (i : ObjectId) (s : Text) : Code S Q R AnswerId :=
  fromCursor m ops i (RegExpProperty.supported s) fun _ =>
    (propertySearch p s).bind (commit m ops p.header s i)

theorem propertyRun_iff (ok : Models sys m ops) (p i s) :
    Implements sys (propertyRun m ops p i s) (fun h => RegExpProperty.run ops p h i s) := by
  refine fromCursor_iff ok i _ (finish := fun n => RegExpCore.commit ops p.header s i
    (p.search s n)) ?_
  intro n
  exact Implements.bind (propertySearch_iff p s n) (next := RegExpCore.commit ops p.header s i)
    (commit_iff ok p.header s i)

def linked (m : Methods S Q R) (ops : Ops S) (p : RegExpNamedContext.Program)
    (i : ObjectId) (s : Text) : Code S Q R AnswerId :=
  fromCursor m ops i (RegExpNamedContext.supported p s) fun _ =>
    ordered (contextSearch p s) (namedCommit m ops p.layout s i)

theorem linked_iff (ok : Models sys m ops) (p i s) :
    Implements sys (linked m ops p i s) (fun h => RegExpNamedContext.run ops p h i s) :=
  fromCursor_iff ok i (RegExpNamedContext.supported p s)
    (finish := RegExpNamedContext.publish ops p s i)
    (fun _ => ordered_iff (contextSearch_iff p s)
      (commit := RegExpNames.publish ops p.layout s i) (namedCommit_iff ok p.layout s i))

end JsProof.Flow.PatternActions
