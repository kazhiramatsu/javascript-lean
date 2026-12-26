import TestNegativeClasses
set_option backward.match.sparseCases false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
namespace JsProof.Test262.Negative.Classes
example : rejects false "class C { accessor value; }" = false := by rfl
example : rejects false "class C { static accessor value; }" = false := by rfl
example : rejects false "class C { acc\\u0065ssor value; }" = true := by rfl
example : rejects false "class C { static acc\\u0065ssor value; }" = true := by rfl
example : rejects false "class C { acc\\u0065ssor\nvalue; }" = false := by rfl
#print axioms JsProof.Test262.Negative.Classes.check
#print axioms JsProof.Test262.Negative.Classes.deletable_iff
#print axioms JsProof.Test262.Negative.Classes.eligible
#print axioms JsProof.Test262.Negative.Classes.Compatible.checked
#print axioms JsProof.Test262.Negative.Classes.no_triple
#print axioms JsProof.Test262.Negative.Classes.fieldSafe_iff
#print axioms JsProof.Test262.Negative.Classes.scan_sound
#print axioms JsProof.Test262.Negative.Classes.recognized
#print axioms JsProof.Test262.Negative.Classes.Permitted.allPairs
#print axioms JsProof.Test262.Negative.Classes.Permitted.allDeclared
#print axioms JsProof.Test262.Negative.Classes.explains
#print axioms JsProof.Test262.Negative.Classes.sound
#print axioms JsProof.Test262.Negative.Classes.rejects_sound
#print axioms JsProof.Test262.Negative.Classes.both
#print axioms JsProof.Test262.Negative.Classes.rejects_both
#print axioms JsProof.Test262.Negative.Classes.SyntaxError.excludes
example : check false "class C { #x; get x(){return this.#x;} }" = none := by rfl
example : check true "class C { #x; get x(){return this.#x;} }" = none := by rfl
example : check false "class C { #x; f = this.#x }" = none := by rfl
example : check true "class C { #x; f = this.#x }" = none := by rfl
example : check false "class C { f = this.#x; #x }" = none := by rfl
example : check true "class C { f = this.#x; #x }" = none := by rfl
example : check false "class C { get #x(){} set #x(v){} }" = none := by rfl
example : check true "class C { get #x(){} set #x(v){} }" = none := by rfl
example : check false "class C { static set #x(v){} static get #x(){} }" = none := by rfl
example : check true "class C { static set #x(v){} static get #x(){} }" = none := by rfl
example : check false "class C { #x; static #X; }" = none := by rfl
example : check true "class C { #x; static #X; }" = none := by rfl
example : check false "class C { static #prototype; }" = none := by rfl
example : check true "class C { static #prototype; }" = none := by rfl
example : check false "class C { static constructor(){} constructor(){} }" = none := by rfl
example : check true "class C { static constructor(){} constructor(){} }" = none := by rfl
example : check false "class C { [\"constructor\"]; [\"prototype\"]; }" = none := by rfl
example : check true "class C { [\"constructor\"]; [\"prototype\"]; }" = none := by rfl
example : check false "class C { static [\"prototype\"](){} }" = none := by rfl
example : check true "class C { static [\"prototype\"](){} }" = none := by rfl
example : check false "class C { prototype(){} }" = none := by rfl
example : check true "class C { prototype(){} }" = none := by rfl
example : check false "class C { #x; a = delete this.#x.p; }" = none := by rfl
example : check true "class C { #x; a = delete this.#x.p; }" = none := by rfl
example : check false "class C { #x; f(){ delete (this.#x.p); } }" = none := by rfl
example : check true "class C { #x; f(){ delete (this.#x.p); } }" = none := by rfl
example : check false "class C { #x; f(){ delete (this.#x).p; } }" = none := by rfl
example : check true "class C { #x; f(){ delete (this.#x).p; } }" = none := by rfl
example : check false "class C { #x; f(){ delete (0,this.#x); } }" = none := by rfl
example : check true "class C { #x; f(){ delete (0,this.#x); } }" = none := by rfl
example : check false "class C { #x; f(){ delete this.x; } }" = none := by rfl
example : check true "class C { #x; f(){ delete this.x; } }" = none := by rfl
example : check false "class C { f = () => obj.arguments; }" = none := by rfl
example : check true "class C { f = () => obj.arguments; }" = none := by rfl
example : check false "class C { x = function(){ return arguments; }; }" = none := by rfl
example : check true "class C { x = function(){ return arguments; }; }" = none := by rfl
example : check false "class C { f = super.value; }" = none := by rfl
example : check true "class C { f = super.value; }" = none := by rfl
example : check false "class C { x = () => this.arguments; }" = none := by rfl
example : check true "class C { x = () => this.arguments; }" = none := by rfl
example : check false "class C extends B { constructor(){super()} }" = none := by rfl
example : check true "class C extends B { constructor(){super()} }" = none := by rfl
example : check false "class C { x = () => y; }" = none := by rfl
example : check true "class C { x = () => y; }" = none := by rfl
example : check false "class C { f = () => { var t = () => ok; t(); } }" = none := by rfl
example : check true "class C { f = () => { var t = () => ok; t(); } }" = none := by rfl
example : check false "class C { foo\nbar(){} }" = none := by rfl
example : check true "class C { foo\nbar(){} }" = none := by rfl
example : check false "class C { foo/*\n*/bar(){} }" = none := by rfl
example : check true "class C { foo/*\n*/bar(){} }" = none := by rfl
example : check false "class C { async\nfoo(){} }" = none := by rfl
example : check true "class C { async\nfoo(){} }" = none := by rfl
example : check false "class C { a\\u0073ync\nfoo(){} }" = none := by rfl
example : check true "class C { a\\u0073ync\nfoo(){} }" = none := by rfl
example : check false "class C { #x\n#y }" = none := by rfl
example : check true "class C { #x\n#y }" = none := by rfl
example : check false "class C { #x; #y; }" = none := by rfl
example : check true "class C { #x; #y; }" = none := by rfl
example : check false "class C { static get x(){} get x(){} }" = none := by rfl
example : check true "class C { static get x(){} get x(){} }" = none := by rfl
example : check false "class C { #x; f(){ this.#\\u0078; } }" = none := by rfl
example : check true "class C { #x; f(){ this.#\\u0078; } }" = none := by rfl
example : check false "class Parent { #x = 1; } class C extends Parent { #x; x = this.#x; }" = none := by rfl
example : check true "class Parent { #x = 1; } class C extends Parent { #x; x = this.#x; }" = none := by rfl
example : check false "class C { f = function(){ this.#x; }; #x; }" = none := by rfl
example : check true "class C { f = function(){ this.#x; }; #x; }" = none := by rfl
example : check false "class C { m(){ class D { #x; } this.#x; } #x; }" = none := by rfl
example : check true "class C { m(){ class D { #x; } this.#x; } #x; }" = none := by rfl
example : check false "class C { #x; f(){ delete this?.#x.p; } }" = none := by rfl
example : check true "class C { #x; f(){ delete this?.#x.p; } }" = none := by rfl
example : check false "class C { v = () => function(){return arguments;}; }" = none := by rfl
example : check true "class C { v = () => function(){return arguments;}; }" = none := by rfl
example : check false "class C { f = () => class { m() { return arguments; } }; }" = none := by rfl
example : check true "class C { f = () => class { m() { return arguments; } }; }" = none := by rfl
example : SyntaxError false "class C { #x; #x; }" := rejects_sound (by rfl)
example : SyntaxError true "class C { #x; #x; }" := rejects_sound (by rfl)
example : SyntaxError false "class C { #x(){} #x; }" := rejects_sound (by rfl)
example : SyntaxError true "class C { #x(){} #x; }" := rejects_sound (by rfl)
example : SyntaxError false "class C { static #x; #x(){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { static #x; #x(){} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { get #x(){} set #x(y){} #x; }" := rejects_sound (by rfl)
example : SyntaxError true "class C { get #x(){} set #x(y){} #x; }" := rejects_sound (by rfl)
example : SyntaxError false "class C { static get #x(){} set #x(y){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { static get #x(){} set #x(y){} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { get #x(){} get #x(){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { get #x(){} get #x(){} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { get #x(){} set #\\u0078(y){} #x; }" := rejects_sound (by rfl)
example : SyntaxError true "class C { get #x(){} set #\\u0078(y){} #x; }" := rejects_sound (by rfl)
example : SyntaxError false "class C { constructor(){} constructor(){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { constructor(){} constructor(){} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { get constructor(){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { get constructor(){} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { async *constructor(){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { async *constructor(){} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { #constructor; }" := rejects_sound (by rfl)
example : SyntaxError true "class C { #constructor; }" := rejects_sound (by rfl)
example : SyntaxError false "class C { static #constructor(){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { static #constructor(){} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { \"constructor\"; }" := rejects_sound (by rfl)
example : SyntaxError true "class C { \"constructor\"; }" := rejects_sound (by rfl)
example : SyntaxError false "class C { static prototype; }" := rejects_sound (by rfl)
example : SyntaxError true "class C { static prototype; }" := rejects_sound (by rfl)
example : SyntaxError false "class C { static get prototype(){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { static get prototype(){} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { static \"prototype\"(){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { static \"prototype\"(){} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { static constructor; }" := rejects_sound (by rfl)
example : SyntaxError true "class C { static constructor; }" := rejects_sound (by rfl)
example : SyntaxError false "class C { #x; x = delete this.#x; }" := rejects_sound (by rfl)
example : SyntaxError true "class C { #x; x = delete this.#x; }" := rejects_sound (by rfl)
example : SyntaxError false "class C { #x; x = delete ((this.#x)); }" := rejects_sound (by rfl)
example : SyntaxError true "class C { #x; x = delete ((this.#x)); }" := rejects_sound (by rfl)
example : SyntaxError false "class C { #x; m(){delete (((this.#x)));} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { #x; m(){delete (((this.#x)));} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { #x; m(){ delete this?.#x; } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { #x; m(){ delete this?.#x; } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { #x; m(){var g = this.f; delete (g().#x); } f(){return this;} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { #x; m(){var g = this.f; delete (g().#x); } f(){return this;} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { #x; m(){var g = this.f; delete g().#m;} f(){return this;} #m(){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { #x; m(){var g = this.f; delete g().#m;} f(){return this;} #m(){} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { x = this.#z; }" := rejects_sound (by rfl)
example : SyntaxError true "class C { x = this.#z; }" := rejects_sound (by rfl)
example : SyntaxError false "class C { x = function(){this.#z;} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { x = function(){this.#z;} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { x = (()=>this)().#z; }" := rejects_sound (by rfl)
example : SyntaxError true "class C { x = (()=>this)().#z; }" := rejects_sound (by rfl)
example : SyntaxError false "class C { m(){ function f(){this.#z} } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { m(){ function f(){this.#z} } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { m(){ class D { #z; } this.#z; } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { m(){ class D { #z; } this.#z; } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { m(){this.#z;} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { m(){this.#z;} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { m(){this.#z; class D extends C { #z; }} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { m(){this.#z; class D extends C { #z; }} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { [this.#z] = \"text\"; }" := rejects_sound (by rfl)
example : SyntaxError true "class C { [this.#z] = \"text\"; }" := rejects_sound (by rfl)
example : SyntaxError false "class Parent { #x = 42; } class C extends Parent { m(){ this.#x; } }" := rejects_sound (by rfl)
example : SyntaxError true "class Parent { #x = 42; } class C extends Parent { m(){ this.#x; } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { #x; } new C().#x;" := rejects_sound (by rfl)
example : SyntaxError true "class C { #x; } new C().#x;" := rejects_sound (by rfl)
example : SyntaxError false "class C { #x; m(){super.#x();} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { #x; m(){super.#x();} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { # x; }" := rejects_sound (by rfl)
example : SyntaxError true "class C { # x; }" := rejects_sound (by rfl)
example : SyntaxError false "class C { #/**/x; }" := rejects_sound (by rfl)
example : SyntaxError true "class C { #/**/x; }" := rejects_sound (by rfl)
example : SyntaxError false "class C { #\\u0000; }" := rejects_sound (by rfl)
example : SyntaxError true "class C { #\\u0000; }" := rejects_sound (by rfl)
example : SyntaxError false "class C { #\\u200Cfoo; }" := rejects_sound (by rfl)
example : SyntaxError true "class C { #\\u200Cfoo; }" := rejects_sound (by rfl)
example : SyntaxError false "class C { \\u0023x; }" := rejects_sound (by rfl)
example : SyntaxError true "class C { \\u0023x; }" := rejects_sound (by rfl)
example : SyntaxError false "class C { #x; m(){ this.# x; } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { #x; m(){ this.# x; } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { a\\u0073ync f(){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { a\\u0073ync f(){} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { st\\u0061tic f(){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { st\\u0061tic f(){} }" := rejects_sound (by rfl)
example : SyntaxError false "class C { #x #y }" := rejects_sound (by rfl)
example : SyntaxError true "class C { #x #y }" := rejects_sound (by rfl)
example : SyntaxError false "class C { field method(){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C { field method(){} }" := rejects_sound (by rfl)
example : SyntaxError false "var C = class { x = arguments; };" := rejects_sound (by rfl)
example : SyntaxError true "var C = class { x = arguments; };" := rejects_sound (by rfl)
example : SyntaxError false "0, class { x = () => arguments; };" := rejects_sound (by rfl)
example : SyntaxError true "0, class { x = () => arguments; };" := rejects_sound (by rfl)
example : SyntaxError false "class C { x = () => arg\\u0075ments; }" := rejects_sound (by rfl)
example : SyntaxError true "class C { x = () => arg\\u0075ments; }" := rejects_sound (by rfl)
example : SyntaxError false "class C { x = {} == arguments; }" := rejects_sound (by rfl)
example : SyntaxError true "class C { x = {} == arguments; }" := rejects_sound (by rfl)
example : SyntaxError false "class C { static [k] = () => false ? {} : arguments; }" := rejects_sound (by rfl)
example : SyntaxError true "class C { static [k] = () => false ? {} : arguments; }" := rejects_sound (by rfl)
example : SyntaxError false "class C { x = () => { var t = () => arguments; t(); } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { x = () => { var t = () => arguments; t(); } }" := rejects_sound (by rfl)
example : SyntaxError false "class C { x = () => typeof super(); }" := rejects_sound (by rfl)
example : SyntaxError true "class C { x = () => typeof super(); }" := rejects_sound (by rfl)
example : SyntaxError false "class C { x = super(); }" := rejects_sound (by rfl)
example : SyntaxError true "class C { x = super(); }" := rejects_sound (by rfl)
example : SyntaxError false "class C { x = () => { var t = () => super(); } }" := rejects_sound (by rfl)
example : SyntaxError true "class C { x = () => { var t = () => super(); } }" := rejects_sound (by rfl)
example : SyntaxError false "class C extends B { f(a = super()){} }" := rejects_sound (by rfl)
example : SyntaxError true "class C extends B { f(a = super()){} }" := rejects_sound (by rfl)
example : SyntaxError false "class C extends B { f() { super() } }" := rejects_sound (by rfl)
example : SyntaxError true "class C extends B { f() { super() } }" := rejects_sound (by rfl)
example : check false "class C { m(){this.#x;} " = none := by rfl
example : check false "class C { #x; #x; } trailing" = none := by rfl
example : check false "class C { static { this.#x; } }" = none := by rfl
example : check false "/* unterminated class C { #x; #x; }" = none := by rfl
example : check false "let s = \"class C { #x; #x; }\";" = none := by rfl
example : check false "class C { x = (v) => v.#x; }" = none := by rfl
example : check false "function f(){ return class C { m(){this.#x;} }; }" = none := by rfl
example : check false "class C { f = (() => super())(); }" = none := by rfl
example : check false "class C { #x; m(){ delete (this.#x || x); } }" = none := by rfl
example : ¬ SyntaxError false "class Empty {}" := by
  apply JsProof.Test262.Negative.Classes.control
    (claim := ⟨[], []⟩) (by rfl)
  intro q mem
  change q ∈ ([] : List Observation) at mem
  cases mem
#print axioms JsProof.Test262.Negative.Classes.control
end JsProof.Test262.Negative.Classes
