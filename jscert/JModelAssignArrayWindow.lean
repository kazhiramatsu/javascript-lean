import JModelAssignArrayCommand

/-! Classify every actual write in one run. The script supplies the
array brand at preparation. Neither the observer nor the caller of
this theorem has to certify the brand at any intermediate heap. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayTransfer
open Objects (Heap Object ObjectId Descriptor Key)
open Objects.Assign (program lengthKey indexKey)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist runs_iff)
open Flow.Linear.Commands (receipt exact_run)
open Flow.PropertyTransfer (Handler Handles)
open Test262.ArrayAssignments (V Realm isArray named methods)
variable {i : ObjectId} {h u t : Realm} {k : Key} {v : V}

open TransferVM (Prefix Continue)
open Objects.Assign (Event)
open Test262.ArrayAssignments (Input Use)

open Objects.Arrays (lengthOf resize asLength)

def Resized (h : Realm) (i : ObjectId) (v : V) (t : Realm) :=
  ∃ o old x n after, h.node i = some o ∧ o.prototype = none ∧ lengthOf o = some (old,true) ∧
    v = .primitive (.number x) ∧ asLength x = some n ∧ resize o old n = (true,after) ∧
    t.node i = some after ∧ lengthOf after = some (n,true)

theorem resized (mark : isArray h i = true)
    (hit : methods.write h i lengthKey v = some (.normal true,t)) : Resized h i v t := by
  obtain ⟨o,old,w,node,proto,size,desc⟩ := shape mark hit
  rcases desc with ⟨_,len⟩|⟨ne,_⟩
  · rcases length_shape len with ⟨_,no,_⟩|⟨x,rfl,val,⟨_,no,_⟩|⟨n,num,eq⟩⟩
    · cases no
    · cases no
    · cases cut : resize o old n with
      | mk ok after =>
        rw [cut] at eq
        cases eq
        exact ⟨_,_,_,_,_,node,proto,size,val,num,cut,Heap.node_setNode node _,
          Objects.Arrays.resize_length ((Objects.Arrays.asLength_iff _ _).mp num).1 cut⟩
  · exact False.elim (ne rfl)

def Facts (i : ObjectId) (k : Key) (v : V) (reply : Objects.Completion Bool) (h t : Realm) :=
  match reply with
  | .throwValue err => InvalidLength h i k v err t
  | .typeError => False
  | .normal b => Frame i h t ∧ (k ≠ lengthKey → Indexed h i k v b t) ∧
      (k = lengthKey → b = false → Blocked h i v t) ∧
      (k = lengthKey → b = true → Resized h i v t)

theorem facts {reply} (mark : isArray h i = true)
    (hit : Runs machine (port (.write i k v)) h reply t) :
    Facts i k v reply h t := by
  have step : methods.write h i k v = some (reply,t) :=
    (TransferVM.request handles).mp hit
  cases reply with
  | normal b =>
    refine ⟨one mark (req := .write i k v) rfl hit,(fun ne => indexed mark ne step),?_,?_⟩
    · rintro rfl rfl; exact blocked mark step
    · rintro rfl rfl; exact resized mark step
  | throwValue err => exact invalid_length mark step
  | typeError =>
    obtain ⟨_,_,_,_,_,_,desc⟩ := shape mark step
    rcases desc with ⟨_,len⟩|⟨_,_,eq⟩
    · rcases length_shape len with ⟨_,no,_⟩|⟨_,_,_,⟨_,no,_⟩|⟨_,_,eq⟩⟩
      · cases no
      · cases no
      · cases eq
    · cases eq

def Writes (h : Realm) (i : ObjectId) (vs : List V)
    (out : TransferVM.Report Test262.ArrayAssignments.State) :=
  ∀ xs j k v reply ys, out.events = xs ++ .write j k v reply :: ys →
    j = i ∧ ∃ prior src d first mid live post residual next,
      xs = prior ++ [.own src k (.normal d),.read src k (.normal v)] ∧
      d.any Descriptor.enumerable = true ∧
      Prefix port h (program (.object i) vs) prior first residual ∧
      Runs machine (port (.own src k)) first (.normal d) mid ∧
      Runs machine (port (.read src k)) mid (.normal v) live ∧
      first = mid ∧ mid = live ∧ Frame i h live ∧
      Prefix port h (program (.object i) vs) xs live (.step (.write j k v) next) ∧
      Runs machine (port (.write j k v)) live reply post ∧ Facts j k v reply live post ∧
      next false = .typeError ∧ Continue port next post reply out.result out.heap ys

theorem writes {vs out} (mark : isArray h i = true)
    (ran : TransferVM.History port methods h (.object i) vs out) :
    Writes h i vs out := by
  intro xs j k v reply ys order
  have run := ran.1
  cases out with
  | mk result heap events =>
    dsimp only at order
    cases order
    obtain ⟨prior,src,d,first,mid,live,post,residual,next,eq,yes,start,seen,got,hit,past,
      stop,after⟩ := TransferVM.written handles run
    obtain ⟨before,rfl⟩ := at_write mark past
    exact ⟨rfl,_,_,_,_,_,_,_,_,_,eq,yes,start,seen,got,
      own ((TransferVM.request handles).mp seen),read ((TransferVM.request handles).mp got),
      before,past,hit,facts before.array hit,stop,after⟩

end JsProof.JSCert.Registered.ArrayTransfer
