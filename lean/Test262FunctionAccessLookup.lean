import Test262FunctionAccessHeap

/-!
OrdinaryGet and OrdinarySet hit the inherited descriptor and preserve every heap node. They record exactly one invocation with the original receiver, with zero arguments for Get or precisely the assigned value for Set. Non-observing OwnProperty, HasProperty and for-in routes do not execute either accessor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionAccess
open Objects (Object Heap ObjectId Descriptor Key)
open GeneratorMeta (V num flag key str fn link hidden)
open Classes.Restricted (RestrictedKey)
open GeneratorMeta (repack unpack)
open Objects (Get Set Search)

def readEvent (a : Layout) (k : Field) : ObjectId × V × List V :=
  ((a.getter k).id,receiver,[])

def writeEvent (a : Layout) (k : Field) (x : V) : ObjectId × V × List V :=
  ((a.setter k).id,receiver,[x])

variable (a : Layout) (f : Subject) (k : Field) (log : Log)

theorem hit :
    Search (realm a f log) 6 (property k) 2 (some ⟨1,poison a k⟩) :=
  .parent rfl (absence f k).1 (absence f k).2 (.own rfl (inherited a k).1)

theorem getter :
    Get invoke (realm a f log) 6 (property k) receiver 2
      (.typeError,realm a f (log ++ [readEvent a k])) :=
  ⟨_,hit a f k log,.getter⟩

theorem setter (x : V) :
    Set invoke (realm a f log) 6 (property k) x receiver 2
      (.typeError,realm a f (log ++ [writeEvent a k x])) :=
  ⟨_,hit a f k log,.setter⟩

/-- For-in examines keys and their descriptors. It never reads the
inherited getter. The property names of the active function and both
modeled prototype objects are all non-enumerable. -/
theorem empty_walk :
    Objects.ForIn.run Objects.ForIn.still 12 (realm a f log) (Objects.ForIn.start 6) =
      some ([],realm a f log) := by
  cases f <;> rfl

theorem hidden_keys :
    Objects.ForIn.Walk Objects.ForIn.still (realm a f log) (Objects.ForIn.start 6)
        [] (realm a f log) ∧
    ∀ name, ¬Objects.ForIn.Visible (realm a f log) (some 6) name := by
  have each := Objects.ForIn.sound (empty_walk a f log)
  refine ⟨each,fun name visible => ?_⟩
  cases ((Objects.ForIn.Walk.exact 6 each).2.2 name).mpr visible

def assigned (a : Layout) (name : String) (k : Field) (log : Log) (x : V) :=
  let f := Subject.ordinary name
  (realm a f log).setNode 8 ((additional f).put (property k) (.fresh x))

/-- The constructed receiver inherits from the ordinary function's
prototype object, not from the function object. No poison accessor is
present along that path. The assignment creates an ordinary data slot. -/
theorem constructed (name : String) (x : V) :
    let h := realm a (.ordinary name) log
    let t := assigned a name k log x
    Get invoke h 6 (key "prototype") receiver 1 (.normal (.object 7),h) ∧
    Search h 8 (property k) 3 none ∧
    Set invoke h 8 (property k) x (.object 8) 3 (.normal true,t) ∧
    Get invoke t 8 (property k) (.object 8) 1 (.normal x,t) ∧
    t.extra = log ∧ t.node 6 = h.node 6 := by
  have gone : Search (realm a (.ordinary name) log) 8 (property k) 3 none := by
    cases k <;> exact .parent rfl rfl rfl (.parent rfl rfl rfl (.missing rfl rfl rfl))
  refine ⟨⟨_,.own rfl (callable_shape name).1,.data⟩,gone,⟨_,gone,.absent (.create rfl rfl rfl)⟩,
    ?_,rfl,rfl⟩
  exact ⟨_,.own rfl (Object.own_put ..),.data⟩

end JsProof.Test262.FunctionAccess
