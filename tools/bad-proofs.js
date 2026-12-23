// Every file in bad-proofs.txt breaks one rule, and the checker must refuse it.
const { makeChecker } = require('../check.js');
const blocks = require('fs').readFileSync(__dirname + '/bad-proofs.txt', 'utf8').split('\n').filter((l) => l && l[0] !== '#');
let c = null, title = '', refused = null, wrong = 0, n = 0;
const finish = () => {
  if (!c) return;
  const good = title.includes('must be accepted');
  n++;
  if (good === !!refused) { wrong++; console.log('WRONG  ' + title + (refused ? ': ' + refused : ': accepted')); }
  else console.log('ok     ' + title + (refused ? '  (' + refused + ')' : ''));
};
for (const l of blocks) {
  if (l[0] === '=') { finish(); c = makeChecker(); title = l.slice(2); refused = null; ['cairn 1', 'p 0 n', 'p S >nn', 'p pick >>non'].forEach((x) => c.line(x)); continue; }
  if (!refused) try { c.line(l); } catch (e) { refused = e.message; }
}
finish();
console.log(n + ' files, ' + wrong + ' wrong');
process.exit(wrong ? 1 : 0);
