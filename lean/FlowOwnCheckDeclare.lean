import FlowOwnCheckDefine

/-!
Declare the receiver only after its own properties have been built.
A child uses the actual object in the environment as its prototype.
A symbol binding consumes one fresh identity. Assignment computes
the identity before allocating a possible function-valued RHS.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.OwnCheckComposition
open Objects OwnCheck
open IntrinsicPlans (Code Machine system Trace seq seq_iff trace_iff ensure ensure_iff)
open GeneratorMeta (V flag unpack)
open Flow (Runs)
variable {A B : Type} {sys : Machine OwnCheck.Context} {s t u : State}
  {i : ObjectId} {k : Key} {v x : V} {name : String} {a : A} {b : B}
  {q : Query} {c : Command} {p : OwnCheck.Program} {cs ds : List Command}

variable {kind : OwnCheck.Intro} {sym : Option String} {init : OwnCheck.Init}

def bindVar (name : String) (v : V) : Op Unit := change fun s => declare s name v

def allocate (parent : ObjectId) : Op ObjectId :=
  create fun s => s.allocate {prototype := some parent}

def child (name parent : String) : Op Unit :=
  (fetch (fun s => lookupId s parent)).bind fun base =>
    (fetch (fun s => guard (ordinary s base).isSome : State → Option Unit)).bind fun _ =>
      (allocate base).bind fun i => bindVar name (.object i)

def introduce (name : String) : OwnCheck.Intro → Op Unit
  | .value v => bindVar name v
  | .symbol => .read fun s =>
    seq (bindVar name (.symbol s.extra.nextSymbol))
      (change fun t => some {t with extra := {t.extra with nextSymbol := s.extra.nextSymbol+1}})
  | .record fields =>
    (allocate objectProto).bind fun i => seq (record i fields) (bindVar name (.object i))
  | .child parent => child name parent

theorem introduce_iff : Runs sys (introduce name kind) s () t ↔ start s name kind = some t := by
  cases kind with
  | value => exact changed
  | symbol =>
    rw [introduce,Runs.read_iff,seq_iff,start]
    constructor
    · rintro ⟨_,first,last⟩
      rw [changed.mp first]
      rw [changed] at last
      exact last
    · intro ok
      obtain ⟨_,ok,next⟩ := unpack ok
      exact ⟨_,changed.mpr ok,changed.mpr next⟩
  | record fields =>
    rw [introduce,allocate,allocated,seq_iff,start]
    constructor
    · rintro ⟨_,builds,last⟩
      simp only [Heap.allocate] at *
      rw [record_iff.mp builds]
      exact changed.mp last
    · intro ok
      obtain ⟨_,builds,declared⟩ := unpack ok
      exact ⟨_,record_iff.mpr builds,changed.mpr declared⟩
  | child parent =>
    rw [introduce,child,fetched,start]
    constructor
    · rintro ⟨_,found,more⟩
      obtain ⟨⟨⟩,ok,next⟩ := fetched.mp more
      rw [found]
      change ((guard (ordinary s _).isSome : Option Unit).bind _) = _
      rw [ok]
      rw [allocate,allocated,bindVar,changed] at next
      exact next
    · intro ok
      obtain ⟨_,found,more⟩ := unpack ok
      obtain ⟨⟨⟩,ok,declared⟩ := unpack more
      exact ⟨_,found,fetched.mpr ⟨(),ok,allocated.mpr (changed.mpr declared)⟩⟩

def symbolWrite (name : String) (sym : Option String) (init : OwnCheck.Init) : Op Unit :=
  (fetch (fun s => lookupId s name)).bind fun i =>
    (fetch (fun s => symbolOf s sym)).bind fun tag =>
      (create (fun s => init.eval s)).bind fun x => change fun s => assign s i (.symbol tag) x

theorem symbol_iff :
    Runs sys (symbolWrite name sym init) s () t ↔ writeSymbol s name sym init = some t := by
  rw [symbolWrite,fetched,writeSymbol]
  constructor
  · rintro ⟨_,found,more⟩
    obtain ⟨_,key,last⟩ := fetched.mp more
    rw [found,key]
    rw [allocated,changed] at last
    exact last
  · intro ok
    obtain ⟨_,found,more⟩ := unpack ok
    obtain ⟨_,key,last⟩ := unpack more
    exact ⟨_,found,fetched.mpr ⟨_,key,allocated.mpr (changed.mpr last)⟩⟩

end JsProof.Test262.OwnCheckComposition
