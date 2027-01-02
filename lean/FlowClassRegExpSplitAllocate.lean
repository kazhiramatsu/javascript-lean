import FlowClassRegExpSplitEngine
import Test262RegExpSplitBindings

/-! A splitter allocates the optional setter, optional getter, and the
    required exec function in order. Both the splitter and the expression
    supplying its constructor have fresh non-aliased identities. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSplitDynamic.SplitFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving changed)
open Flow.Linear.Commands (receipt)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code OutcomeCode fire fires allocate raise)
open RegExpClosures (write localVar read_back)
open RegExpMatch.AccessFlow (path path_effect resolves)
open Values (Text Datum)

open RegExpIterator (functionPrototype)
open SpeciesConstructor (ctorKey)

def optionalFunction : Option α → Code (Option ObjectId)
  | none => .done none
  | some _ => (allocate method).bind fun i => .done (some i)

theorem optional_effect (a : Option α) (h) :
    effect (optionalFunction a) h = some (optional h a) := by
  cases a <;> rfl

def build (b : Machine) : Code ObjectId :=
  (allocate (proto 0)).bind fun i =>
  (optionalFunction b.set).bind fun set =>
  (optionalFunction b.get).bind fun get =>
  (allocate method).bind fun fn =>
    if set = b.writeId i ∧ get = b.readId i ∧ fn = b.exec i then
      .read fun h => .write (h.setNode i (b.node i)) (.done i)
    else .blocked "inconsistent splitter identity"

theorem build_effect (b h) : effect (build b) h = make b h := by
  have total (o h) : effect (allocate o) h = some (h.allocate o) := rfl
  rw [build,sequence,total]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,optional_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,optional_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,total]
  dsimp only [make,Option.bind_eq_bind,Option.bind_some]
  split <;> rfl

theorem build_iff {b h i t} : Runs machine (build b) h i t ↔ Made b h i t := by
  rw [Flow.Linear.runs_iff,build_effect]
  refine ⟨made,?_⟩
  rintro ⟨u,v,w,z,first,_,put,get,call,rfl⟩
  simp only [make,first,put,get,call,true_and,ite_true]

def holder : Code ObjectId :=
  (allocate method).bind fun fn =>
  (allocate (proto 0 [(ctorKey,BoxedBrand.link fn)])).bind fun p =>
    let o := proto functionPrototype [(RegExpConstructor.protoKey,.data (.object p) true false false)]
    .read fun h => .write (h.setNode fn o) (.done fn)

theorem holder_effect (h) : effect holder h = some (RegExpSplitRealm.holder h) := rfl

def newReceiver : Code ObjectId :=
  (allocate (proto 0)).bind fun i => holder.bind fun fn =>
    .read fun h => .write (h.setNode i (proto 0 [(ctorKey,.fresh (.object fn))])) (.done i)

theorem receiver_effect (h) : effect newReceiver h = some (receiver h) := rfl

end JsProof.Test262.RegExpSplitDynamic.SplitFlow
