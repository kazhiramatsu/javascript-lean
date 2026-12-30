import Test262SmClassConstructGetter

/-!
Successful execution allocates four instances in order, runs the ordinary and shared methods, resumes a generator and invokes the final getter. The resulting heap is threaded through the complete trace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassConstruct
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SmSuperSpread (cls)

open SmSuperDispatch (number)

open Objects.Iteration
open SmClassMembers (Entry Constructor Definition Body Defined define define_iff dataFn dataFn_iff held same endCheck)


open SmClassMembers (Closure start)
def ordinary (cs : List Closure) (h : Store) (x i : Nat) (k : String) (expected : Nat) : Option Unit := do
  let (_,n) ← invoke cs h x i k .method
  guard (HarnessSelf.equal (num n) (num expected))

def Ordinary (cs : List Closure) (h : Store) (x i : Nat) (k : String) (expected : Nat) :=
  ∃ f n, Invoked cs h x i k .method f n ∧ num n = num expected

theorem ordinary_iff {cs h x i k e} : ordinary cs h x i k e = some () ↔ Ordinary cs h x i k e := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,run,test⟩ := unpack ok
    exact ⟨_,_,invoke_iff.mp run,(HarnessSelf.same_iff _ _).mp (guarded test)⟩
  · rintro ⟨_,_,run,eq⟩;exact repack (invoke_iff.mpr run) (held ((HarnessSelf.same_iff _ _).mpr eq))

def implicitRun (d : Definition) (c : Claims) : Option Store := do
  guard d.ctor.isNone
  let s ← define start "base" d
  let (_,u) ← createOne s.heap
  let (x,t) ← createOne u
  let () ← ordinary s.closures t x protoId "method" c.ordinary
  let (y,v) ← createOne t
  let (f,n) ← invoke s.closures v y protoId "gen" .generator
  let w ← generate v f n c.generated
  let () ← ordinary s.closures w classId classId "sMethod" c.shared
  let (_,r) ← createOne w
  let () ← answer s.closures r c.answer
  pure r

def ImplicitRun (d : Definition) (c : Claims) (r : Store) :=
  d.ctor.isNone = true ∧ ∃ s first u x t y v f n w z,
    Defined start "base" d s ∧ Instance s.heap first u ∧
    Instance u x t ∧ Ordinary s.closures t x protoId "method" c.ordinary ∧
    Instance t y v ∧ Invoked s.closures v y protoId "gen" .generator f n ∧
    Generated v f n c.generated w ∧ Ordinary s.closures w classId classId "sMethod" c.shared ∧
    Instance w z r ∧ Answered s.closures r c.answer

theorem implicitRun_iff {d c r} : implicitRun d c = some r ↔ ImplicitRun d c r := by
  constructor
  · intro ok
    obtain ⟨_,empty,a⟩ := unpack ok
    obtain ⟨s,layout,b⟩ := unpack a
    obtain ⟨⟨first,u⟩,create1,next1⟩ := unpack b
    obtain ⟨⟨x,t⟩,create2,next2⟩ := unpack next1
    obtain ⟨⟨⟩,method,next3⟩ := unpack next2
    obtain ⟨⟨y,v⟩,create3,next4⟩ := unpack next3
    obtain ⟨⟨f,n⟩,inv,next5⟩ := unpack next4
    obtain ⟨w,gen,next6⟩ := unpack next5
    obtain ⟨⟨⟩,shared,next7⟩ := unpack next6
    obtain ⟨⟨z,_⟩,create4,next8⟩ := unpack next7
    obtain ⟨⟨⟩,getter,done⟩ := unpack next8
    cases done
    exact ⟨guarded empty,s,first,u,x,t,y,v,f,n,w,z,define_iff.mp layout,
      createOne_iff.mp create1,createOne_iff.mp create2,ordinary_iff.mp method,
      createOne_iff.mp create3,invoke_iff.mp inv,generate_iff.mp gen,ordinary_iff.mp shared,
      createOne_iff.mp create4,answer_iff.mp getter⟩
  · rintro ⟨empty,_,_,_,_,_,_,_,_,_,_,_,layout,c1,c2,a,c3,i,g,b,c4,v⟩
    refine repack (held empty) (repack (define_iff.mpr layout) ?_)
    refine repack (createOne_iff.mpr c1) (repack (createOne_iff.mpr c2) ?_)
    refine repack (ordinary_iff.mpr a) (repack (createOne_iff.mpr c3) ?_)
    refine repack (invoke_iff.mpr i) (repack (generate_iff.mpr g) ?_)
    exact repack (ordinary_iff.mpr b) (repack (createOne_iff.mpr c4) (repack (answer_iff.mpr v) rfl))

theorem ImplicitRun.calls {d c t} (ok : ImplicitRun d c t) :
    ∃ cs x y u a v b,
      Ordinary cs u x protoId "method" c.ordinary ∧
      Invoked cs v y protoId "gen" .generator a b ∧
      num b = num c.generated ∧
      (∃ w, Ordinary cs w classId classId "sMethod" c.shared) ∧
      ∃ z, Get (getters cs z) t z (key "answer") (.object z) 2 (.normal (num c.answer),t) := by
  obtain ⟨_,s,_,_,_,_,_,_,_,_,_,_,_,_,_,a,_,i,g,b,last,read⟩ := ok
  exact ⟨s.closures,_,_,_,_,_,_,a,i,g.returns,⟨_,b⟩,⟨_,read.accessed last⟩⟩

end JsProof.Test262.SmClassConstruct
