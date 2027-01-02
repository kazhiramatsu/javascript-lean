import FlowLexicalUpdateArray

/-!
IteratorClose first reads return on the iterator prototype chain.
The missing method preserves the exception without a call. The
enumeration branch makes no such lookup. Both restore the parent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalUpdateComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open LexicalInit (Site Store Chain)
open LexicalInitComposition (access access_eq reserve install install_eq)
open ForOf.Lexical (Atom num)
open LexicalUpdate (active numeric Computes)
variable {i : Site} {env : Chain} {s t : Store}
open LexicalUpdate (slots array current initialValue iterator noCall Counts totals)
open ForOf.Sparse (realm)
variable {a b c : Nat} {iterate : Bool} {counts : Counts}


def finish (iterate : Bool) (pending : ForOf.Exit) : Code Counts ForOf.Exit :=
  if iterate then
    (isolate iterator (AnnexIteration.read noCall 0 (.string (GeneratorMeta.ascii "return"))
      (.object 0) 4)).bind fun
      | (.normal (.primitive .undef),_) =>
        .read fun c => .write { c with lookups := c.lookups + 1 } (.done pending)
      | _ => .blocked "unexpected iterator return"
  else .done pending

theorem finish_eq (iterate : Bool) (pending : ForOf.Exit) (c : Counts) :
    effect (finish iterate pending) c = LexicalUpdate.finish iterate pending c := by
  cases iterate with
  | false => rfl
  | true =>
    rw [LexicalUpdate.iterator_close,finish,ite_eq_left rfl,sequence,isolate_eq,
      AnnexIteration.read_eq,Objects.get_iff.mp LexicalUpdate.no_return]
    rfl

abbrev Answer := Chain × ForOf.Exit × Counts

def restore (iterate : Bool) (parent : Chain) (reason : ForOf.Exit) (counts : Counts) :
    Code Store Answer :=
  (isolate counts (finish iterate (reason.fill (some .undef)))).bind fun r => .done (parent,r)

def project (r : LexicalUpdate.Result) : Answer × Store := ((r.restored,r.exit,r.counts),r.heap)

theorem restore_eq (iterate : Bool) (parent : Chain) (reason : ForOf.Exit) (counts : Counts)
    (s : Store) :
    effect (restore iterate parent reason counts) s =
      (LexicalUpdate.leave iterate parent s reason counts).map project := by
  rw [restore,sequence,isolate_eq,finish_eq,LexicalUpdate.leave]
  cases LexicalUpdate.finish iterate (reason.fill (some .undef)) counts <;> rfl

def loop (strict iterate : Bool) (a b c : Nat) (i : Site) (parent : Chain)
    (counts : Counts) : Code Store Answer :=
  (first iterate a b c).bind fun x =>
    (activate i x).bind fun _ =>
      (post strict (LexicalInit.bind i true parent)).bind fun
        | .error (.immutable _) => restore iterate parent (.raised .typeError) counts
        | _ => .blocked "expected immutable update"

theorem loop_eq (strict iterate : Bool) (a b c : Nat) (i : Site) (parent : Chain)
    (counts : Counts) (s : Store) :
    effect (loop strict iterate a b c i parent counts) s =
      (LexicalUpdate.loop strict iterate a b c i parent s counts).map project := by
  rw [loop,sequence,first_eq,LexicalUpdate.loop,LexicalUpdate.head_value]
  dsimp only [Bind.bind,Option.bind,Option.map]
  rw [resume,activate_eq]
  cases LexicalInit.install i (initialValue iterate a) (LexicalInit.reserve i true s) with
  | none => rfl
  | some t =>
    dsimp only [Bind.bind,Option.bind]
    rw [sequence,post_eq]
    cases LexicalUpdate.post strict (LexicalInit.bind i true parent) t with
    | none => rfl
    | some x =>
      obtain ⟨out,u⟩ := x
      cases out with
      | ok => rfl
      | error fault =>
        cases fault with
        | immutable => exact restore_eq ..
        | _ => rfl

theorem loop_iff {strict : Bool} {out : Answer} :
    Trace (loop strict iterate a b c i env counts) s out t ↔
      LexicalUpdate.loop strict iterate a b c i env s counts = some ⟨out.1,t,out.2.1,out.2.2⟩ := by
  rw [Trace,trace_iff,loop_eq]
  cases LexicalUpdate.loop strict iterate a b c i env s counts with
  | none => exact ⟨(fun h => nomatch h),fun h => nomatch h⟩
  | some x =>
    obtain ⟨m,v,r,z⟩ := x
    obtain ⟨q,y,w⟩ := out
    constructor <;> intro h <;> cases h <;> rfl

end JsProof.Test262.LexicalUpdateComposition
