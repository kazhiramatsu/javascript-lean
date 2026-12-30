import Test262SmIterationGcTry

/-!
The operand of yield is evaluated while its enclosing generator is executing. Validation refuses next or throw before using the supplied value. The three checked TypeErrors are allocated one after another in the same realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmIterationGc
open Objects
open Values (Text Number Datum)
open GeneratorMeta (V Store key num str flag ascii unpack repack)
open GeneratorControl (Flow Trace drive Exit injected)
open YieldDelegate (Request)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open SmGeneratorSyntax (directive)

def recurse (name : String) (msg : List Lexeme) (ts : Tokens) : Option Tokens := do
  let t ← iteratorStart (← beginFn name [] ts)
  let t ← simpleYield ([.word "iter",.dot] ++ msg) t
  let t ← assignIter "g" (← take [.rc] t)
  take [.rc] (← stmt [.word "iter",.dot,.word "next",.lp,.rp] (← afterWord "return" t))

def recursion (ts : Tokens) : Option Unit := do
  let a := "TestNextRecursion"
  let b := "TestSendRecursion"
  let c := "TestThrowRecursion"
  let t ← recurse a [.word "next",.lp,.rp] (← beginFn "TestRecursion" [] ts)
  let t ← recurse b [.word "next",.lp,.number 42,.rp] t
  let t ← recurse c [.word "throw",.lp,.number 1,.rp] t
  let check := fun name => stmt [.word "assert",.dot,.word "throws",.lp,.word "TypeError",
    .comma,.word name,.rp]
  let t ← check c (← check b (← check a t))
  let [] ← fnCall "TestRecursion" [] (← take [.rc] t) | none
  pure ()

def typeProto : Object :=
  {prototype := some 5,properties :=
    [TryCatch.field "constructor" (.object 14),TryCatch.field "name" (str "TypeError")]}

def issue : Object := {prototype := some 15}

def raised : TryCatch.Action :=
  fun h => some (.thrown (.object h.nodes.length),(h.allocate issue).2)

structure Refused (r : Request) (h t : TryCatch.World) : Prop where
  method : r.method = .next ∨ r.method = .raise
  guard : Generator.validate (busy.slot ()) () (.object 0) = .typeError
  early : Generator.Resumed busy () () (.object 0) (.typeError,())
  fresh : h.node h.nodes.length = none
  allocated : t.node h.nodes.length = some issue
  preserved : ∀ i o, h.node i = some o → t.node i = some o
  catches : TryFlow.Execution .undef raised (some (SmCaught.catchError 14)) none h (.returned .undef,t)

theorem refuses {h : TryCatch.World} (q : Request) (ok : q.method = .next ∨ q.method = .raise)
    (parent : h.node 15 = some typeProto) :
    Refused q h (h.allocate issue).2 ∧ (h.allocate issue).2.node 15 = some typeProto := by
  have proto := Heap.allocate_preserves parent issue
  have seen : Get TryCatch.calls (h.allocate issue).2 h.nodes.length (key "constructor")
      (.object h.nodes.length) 2 (.normal (.object 14),(h.allocate issue).2) :=
    ⟨_,.parent (h.node_allocate issue) rfl rfl (.own proto rfl),.data⟩
  have check : SmCaught.catchError 14 (.object h.nodes.length) (h.allocate issue).2 =
      some (.returned .undef,(h.allocate issue).2) := by
    simp only [SmCaught.catchError]
    rw [get_iff.mp seen];rfl
  exact ⟨⟨ok,rfl,Generator.executing (b:=()) (c:=()) rfl,h.allocate_fresh issue,
    h.node_allocate issue,fun _ _ p => Heap.allocate_preserves p _,
    TryFlow.caught (x:=Objects.Value.object h.nodes.length) (t:=(h.allocate issue).2) rfl check⟩,
    proto⟩

def ReentryAt (h : TryCatch.World) := ∃ a b c,
  Refused ⟨.next,.undef⟩ h a ∧
  Refused ⟨.next,num 42⟩ a b ∧ Refused ⟨.raise,num 1⟩ b c

theorem reentry_at {h : TryCatch.World} (ok : h.node 15 = some typeProto) : ReentryAt h := by
  obtain ⟨a,x⟩ := refuses ⟨.next,.undef⟩ (.inl rfl) ok
  obtain ⟨b,y⟩ := refuses ⟨.next,num 42⟩ (.inl rfl) x
  obtain ⟨c,_⟩ := refuses ⟨.raise,num 1⟩ (.inr rfl) y
  exact ⟨_,_,_,a,b,c⟩

def Reentered := ReentryAt HarnessSelf.initial

theorem reentered : Reentered := reentry_at rfl

end JsProof.Test262.SmIterationGc
