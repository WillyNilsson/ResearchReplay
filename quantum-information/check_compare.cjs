// Optional offline check. Run using node check_compare.cjs next to compare.html.
const assert=require("node:assert/strict");
const fs=require("node:fs");
const vm=require("node:vm");
const html=fs.readFileSync("compare.html","utf8");
const source=html.split("<script>")[1].split("</script>")[0];
function element(){
  return {style:{},handlers:{},children:[],
    setAttribute(k,v){this[k]=v},addEventListener(k,v){this.handlers[k]=v},
    append(...args){this.children.push(...args)},replaceChildren(){this.children=[]}};
}
const elements=Object.fromEntries(Array.from(html.matchAll(/ id="([^"]+)"/g),x=>[x[1],element()]));
for(const m of html.matchAll(/<input id="(\w+)"[^>]* value="([^"]+)">/g)) elements[m[1]].value=m[2];
const examples=Array.from(html.matchAll(/<button data-example="(\d+)"/g),()=>element());
const document={getElementById:name=>elements[name],createElement:()=>element(),querySelectorAll:()=>examples};
const context={document};
vm.runInNewContext(source.replace("function update(){","globalThis.compare=compare; function update(){"),context);
const result=()=>elements.results.children.map(r=>r.children[3].textContent==="Pass"?1:0).join("");
assert.equal(examples.length,4);
assert.equal(result(),"1010111");
examples[1].handlers.click();
// At v=0.6 the curvature coefficient is 0.64*log(2)/0.6 < 0.8.
assert.equal(result(),"1100110");
examples[3].handlers.click();
assert.equal(result(),"1111111");
examples[2].handlers.click();
elements.v.value="100";
elements.v.handlers.input();
assert.equal(result(),"1111111");
const grid=Array.from({length:11},(_,i)=>i/10);
let count=0;
function data(c,r) {
  const x=1-c*c;
  const h=t=>t===0?0:-t*Math.log(t);
  return [r*Math.sqrt(x),r*x,r*(1-c),r,r*(h((1+c)/2)+h((1-c)/2)),
          c===1?0:c===0?r:r*x*Math.log((1+c)/(1-c))/(2*c)];
}
for(const u of grid)for(const e of grid)for(const v of grid)for(const f of grid){
  const A=data(u,1-e),B=data(v,1-f), rows=context.compare(u,e,v,f);
  const pairs=[[0,1],[0,2],[3,1],[3,2],[4,1],[5,1],[3,1]];
  for(let i=0;i<7;i++){
    const expected=v===1||pairs[i].every(j=>A[j]+1e-12>=B[j]);
    assert.equal(rows[i].pass,expected);
    assert.ok(rows[i].need>=0&&rows[i].need<=1);
    count++;
  }
}
console.log("Screen logic passed for all controls and "+count+" decisions on an 11^4 grid.");
