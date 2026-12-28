import Test262RegExpDetachedInstall

/-! Array literal evaluation, forEach lookup, callback allocation
and the thisArg expression run in order. Replay the full callback
machine. Its trace contains the captured keys, indices and original
array, and each visited invocation defines the corresponding getter. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpDetached
open Objects
open Values (Text)
open StringScripts (World State getter)
open RegExpFlagError (fn)
open ArrayCallback (indexValue Invocation Event Request Loop prepare ready Executes Visits)

def text (x : Text) := Objects.Value.primitive (.text x)
def buffer (xs : List Text) := ArrayCallback.Dense.buffer (some 1) (xs.map text)

def request (i f : ObjectId) : Request :=
  ⟨.forEach,.object i,.object f,some global⟩

def event (i f k : ObjectId) (s : Text) : Event :=
  ⟨k,.normal (some (text s)),some ⟨.object f,global,[text s,indexValue k,.object i]⟩⟩

def events (i f : ObjectId) : Nat → List Text → List Event
  | _,[] => []
  | k,x::xs => event i f k x :: events i f (k+1) xs

def loop (i f n : Nat) : Loop State := ⟨ops f,request i f,i,n,none⟩

variable {h u : World} {i f k : Nat} {xs : List Text}

theorem prepared (node : h.node i = some (buffer xs)) (bound : xs.length ≤ Arrays.maxLength)
    (f : ObjectId) :
    prepare (ops f) h (request i f) = some (.normal (loop i f xs.length),h) := by
  have found := (ArrayCallback.Dense.data getter node (key := Assign.lengthKey)
    (x := indexValue (xs.map text).length) (w := true) (e := false) (c := false) rfl).2
  rw [List.length_map] at found
  have got : (ops f).base.get h i Assign.lengthKey = some (.normal (indexValue xs.length),h) := found
  have cast : (ops f).base.convert h (indexValue xs.length) =
      some (.normal (ArraySearch.truncate (.ofNat xs.length)),h) := rfl
  rw [ArrayCallback.captured (i := i) (t := h) rfl got cast,
    ArraySearch.length_nat (Nat.le_trans bound (by decide))]
  exact ArrayCallback.no_allocation (show (ops f).callable h (request i f).callback = true
    from decide_eq_true rfl) rfl

def visit (xs : List Text) (h : World) : Option World := do
  if xs.length ≤ Arrays.maxLength then
    let (i,t) := h.allocate (buffer xs)
    if (iterator i).check t then
      let (f,b) := t.allocate fn
      let trail ← ArrayCallback.run (ops f) b (request i f) xs.length
      if trail.result = .normal .undef ∧ trail.events = events i f 0 xs then return trail.heap
      else none
    else none
  else none

structure Visited (xs : List Text) (h : World) (i f : ObjectId) (u : World) : Prop where
  array : Arrays.literal (some 1) ((xs.map text).map some) = some (buffer xs)
  fresh : h.node i = none
  receiver : (h.allocate (buffer xs)).2.node i = some (buffer xs)
  method : (iterator i).Read (h.allocate (buffer xs)).2
  callback : (h.allocate (buffer xs)).2.node f = none
  run : ∃ b, (h.allocate (buffer xs)).2.allocate fn = (f,b) ∧ b.node f = some fn ∧
    Executes (ops f) b (request i f) ⟨.normal .undef,u,events i f 0 xs⟩ ∧
    Visits (loop i f xs.length) b (loop i f xs.length).begin 0 ⟨.normal .undef,u,events i f 0 xs⟩

theorem visited (ok : visit xs h = some u) : ∃ i f, Visited xs h i f u := by
  unfold visit at ok
  split at ok
  next small =>
    dsimp only at ok
    split at ok
    next found =>
      obtain ⟨⟨r,z,log⟩,ran,done⟩ := Assign.bind_some_iff.mp ok
      split at done
      next accepted =>
        obtain ⟨rfl,rfl⟩ := accepted
        cases done
        let t := (h.allocate (buffer xs)).2
        let b := (t.allocate fn).2
        have prep := prepared (Heap.allocate_preserves (h.node_allocate (buffer xs)) fn) small
          ((h.allocate (buffer xs)).2.allocate fn).1
        have exec := (ArrayCallback.run_iff.mp ran).1
        refine ⟨h.nodes.length,t.nodes.length,?_,h.allocate_fresh (buffer xs),h.node_allocate (buffer xs),
          RegExpMatch.Lookup.read found,t.allocate_fresh fn,b,rfl,t.node_allocate fn,exec,?_⟩
        · rw [Arrays.literal,List.length_map,List.length_map,ite_eq_left small,buffer,ArrayCallback.Dense.buffer,List.length_map]
        · rw [ArrayCallback.run,prep] at ran
          exact (ArrayCallback.scan_iff.mp ran).1
      next => cases done
    next => cases ok
  next => cases ok

theorem Visited.applied (ok : Visited xs h i f u) (logged : event i f k x ∈ events i f 0 xs) :
    ∃ t z, Defined t x z := by
  obtain ⟨_,_,_,_,ran⟩ := ok.run
  obtain ⟨t,reply,used⟩ := ran.called (event := event i f k x) logged rfl
  obtain ⟨_,_,z,shape,_,_,step,_⟩ := invoked (cb := f) (h := t)
    (req := ⟨.object f,global,[text x,ArrayCallback.indexValue k,.object i]⟩) used
  cases shape
  exact ⟨t,z,step⟩

end JsProof.Test262.RegExpDetached
