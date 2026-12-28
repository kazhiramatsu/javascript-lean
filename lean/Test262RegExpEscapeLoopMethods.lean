import ObjectArrayDenseLookup
import ObjectArrayDenseTrace
import ObjectStringSplit
import Test262RegExpEscapeLoopHex

/-! Ordinary reads in a projected realm. On primitive bases the named
methods are inherited from the intrinsic prototypes. The separator is
the empty string, whose prototype chain has no @@split. The array
receiver and the subsequently created arrow have distinct identities. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpEscapeLoop
open Objects
open Values (Text Number)
open StringScripts (World proto getter)
open PrimitiveHome (key)
open BoxedBrand (link)

def stringOrigin := proto 0 [(key "split",link 11),(.symbol Symbols.Constant.iterator.id,link 12),
  (key "codePointAt",link 13)]
def numberOrigin := proto 0 [(key "toString",link 14)]
def arrayOrigin := (Arrays.build (some 0) 0 []).put (key "forEach") (link 15)

def realm : World :=
  let h := RegExpEscape.initial
  {h with nodes := h.nodes ++ [stringOrigin,numberOrigin,arrayOrigin,
    proto 1,proto 1,proto 1,proto 1,proto 1]}

def Reads (i : ObjectId) (k : Key) (r : Objects.Value) (fn : ObjectId) :=
  Get getter realm i k r 2 (.normal (.object fn),realm)

structure Intrinsics : Prop where
  methods : RegExpEscape.Installed
  splitEntry : Properties.Method.mk ["String","prototype"] "split" "split" 2 ∈ Properties.standard "String"
  pointEntry : Properties.Method.mk ["String","prototype"] "codePointAt" "codePointAt" 1 ∈
    Properties.standard "String"
  hexEntry : Properties.Method.mk ["Number","prototype"] "toString" "toString" 1 ∈
    Properties.standard "Number"
  eachEntry : Properties.Method.mk ["Array","prototype"] "forEach" "forEach" 1 ∈
    Properties.standard "Array"
  split : ∀ s, Reads 8 (key "split") (.primitive (.text s)) 11
  point : ∀ s, Reads 8 (key "codePointAt") (.primitive (.text s)) 13
  iterator : ∀ s, Reads 8 (.symbol Symbols.Constant.iterator.id) (.primitive (.text s)) 12
  radix : ∀ n, Reads 9 (key "toString") (.primitive (.number n)) 14
  noHook : Get getter realm 8 (.symbol Symbols.Constant.split.id) (.primitive (.text [])) 2
    (.normal .undef,realm)

theorem intrinsic : Intrinsics :=
  ⟨RegExpEscape.installed,StringPosition.listed 35 rfl,StringPosition.listed 18 rfl,
    StringPosition.listed 11 rfl,StringPosition.listed 23 rfl,
    (fun _ => get_iff.mpr rfl),(fun _ => get_iff.mpr rfl),(fun _ => get_iff.mpr rfl),
    (fun _ => get_iff.mpr rfl),get_iff.mpr rfl⟩

def array (xs : List Objects.Value) := ArrayCallback.Dense.buffer (some 10) xs
def allocated (xs : List Objects.Value) := (realm.allocate (array xs)).2
def running (xs : List Objects.Value) := ((allocated xs).allocate (proto 1)).2

structure Layout (xs : List Objects.Value) : Prop where
  newArray : realm.allocate (array xs) = (16,allocated xs)
  fresh : realm.node 16 = none
  inherited : Get getter (allocated xs) 16 (key "forEach") (.object 16) 2
    (.normal (.object 15),allocated xs)
  newArrow : (allocated xs).allocate (proto 1) = (17,running xs)
  arrowFresh : (allocated xs).node 17 = none
  contents : (running xs).node 16 = some (array xs)
  resolves : RegExpMatch.Resolved (running xs) RegExpEscape.escapeRefs

theorem layout {xs : List Objects.Value} (ok : xs.length ≤ Arrays.maxLength) : Layout xs := by
  have node : (allocated xs).node 16 = some (array xs) := realm.node_allocate _
  have parent : (allocated xs).node 10 = some arrayOrigin :=
    Heap.allocate_preserves (h := realm) (i := 10) rfl _
  refine ⟨rfl,rfl,?_,rfl,rfl,Heap.allocate_preserves node _,RegExpMatch.resolved rfl⟩
  exact ArrayCallback.Dense.inherited getter rfl (by decide) ok node parent
    (w := true) (e := false) (c := true) rfl

end JsProof.Test262.RegExpEscapeLoop
