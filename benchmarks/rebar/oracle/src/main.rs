//! Test-only reference; never linked to or invoked by moregex matching.
use regex_automata::{meta::Regex, util::syntax};
use regex_syntax::{hir::{Class, HirKind}, ParserBuilder};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.first().map(String::as_str) == Some("tables") {
        for (name, pattern) in [("WORD", r"\w"), ("DIGIT", r"\d"), ("SPACE", r"\s"), ("LETTER", r"\p{L}")] {
            let hir = ParserBuilder::new().unicode(true).build().parse(pattern).unwrap();
            let HirKind::Class(Class::Unicode(class)) = hir.kind() else { panic!("expected Unicode class") };
            for range in class.ranges() {
                println!("{},{},{}", name, range.start() as u32, range.end() as u32);
            }
        }
        return;
    }
    let re = Regex::builder()
        .configure(Regex::config().utf8_empty(false).nfa_size_limit(Some(100 << 20)))
        .syntax(syntax::Config::new().utf8(false).unicode(args[0] == "true").case_insensitive(args[1] == "true"))
        .build_many(&args[3..]).unwrap();
    for found in re.find_iter(args[2].as_bytes()) {
        println!("{},{},{}", found.pattern().as_usize(), found.start(), found.end());
    }
}
